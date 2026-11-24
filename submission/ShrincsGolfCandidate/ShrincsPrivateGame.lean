import ShrincsGolfCandidate.ShrincsPrivateSigning
import ShrincsGolfCandidate.ShrincsSplitGame

/-! The complete adaptive signing game with both secret halves abstracted by
private oracle requests. The split game has no secret-key argument. -/
namespace ShrincsGolfCandidate.ShrincsPrivateGame
open ShrincsGolf OracleComp OracleSpec
open ShrincsPrivateCoupling ShrincsPrivateEncoding
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

abbrev sizes := ShrincsContract.sizes
abbrev SplitProgram := OracleComp SplitWorld

def realize (key : SecretKey) : QueryImpl SplitWorld (OracleComp World) :=
  QueryImpl.ofLift unifSpec (OracleComp World) +
    (ShrincsPrivateSigning.realize key).liftTarget (OracleComp World)

def forward : QueryImpl World SplitProgram :=
  QueryImpl.ofLift unifSpec SplitProgram +
    (fun q : Query => (query (spec := SplitWorld) (.inr (.inl q)) : SplitProgram (BitVec 256)))

theorem realize_lift {α : Type} (key : SecretKey)
    (program : OracleComp SplitSpec α) :
    simulateQ (realize key) (liftM program : SplitProgram α) =
      (liftM (simulateQ (ShrincsPrivateSigning.realize key) program) : OracleComp World α) := by
  rw [realize, QueryImpl.simulateQ_add_liftM_right, simulateQ_liftTarget]

theorem realize_forward (key : SecretKey) (q : World.Domain) :
    simulateQ (realize key) (forward q) = (liftM (World.query q) : OracleComp World _) := by
  cases q with
  | inl coin =>
      change simulateQ (realize key) (liftM (unifSpec.query coin) : SplitProgram _) = _
      rw [realize, QueryImpl.simulateQ_add_liftM_query_left]
      rfl
  | inr request =>
      change simulateQ (realize key)
        (liftM (SplitWorld.query (.inr (.inl request))) : SplitProgram _) = _
      rw [simulateQ_spec_query]
      rfl

def signingOracle : QueryImpl (SigningSpec sizes) (WriterT (SigningLog sizes) SplitProgram) :=
  QueryImpl.withLogging fun message =>
    some <$> (liftM (ShrincsPrivateSigning.sign message) : SplitProgram ShrincsCompact.Signature)

def handlers : QueryImpl (World + SigningSpec sizes) (WriterT (SigningLog sizes) SplitProgram) :=
  forward.liftTarget (WriterT (SigningLog sizes) SplitProgram) + signingOracle

abbrev rawPrograms := ShrincsSplitGame.rawPrograms ShrincsMachine.publicSeed

def rawHandlers (key : SecretKey) :
    QueryImpl (World + SigningSpec sizes)
      (WriterT (SigningLog sizes) (OracleComp World)) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    ShrincsSecurityGame.signingOracle rawPrograms key

theorem realize_logged {ι : Type} {spec : OracleSpec ι} (key : SecretKey)
    (source : QueryImpl spec SplitProgram) (target : QueryImpl spec (OracleComp World))
    (eq_response : ∀ q, simulateQ (realize key) (source q) = target q) (q : spec.Domain) :
    simulateQ (realize key) ((QueryImpl.withLogging source q).run) =
      (QueryImpl.withLogging target q).run := by
  rw [QueryImpl.run_withLogging_apply, QueryImpl.run_withLogging_apply]
  simp only [simulateQ_bind, simulateQ_pure, eq_response]

theorem realize_response (key : SecretKey) (message : Message) :
    simulateQ (realize key)
      (some <$> (liftM (ShrincsPrivateSigning.sign message) :
        SplitProgram ShrincsCompact.Signature)) =
      (liftM (rawPrograms .sign (key, message)) :
        OracleComp World (Option ShrincsCompact.Signature)) := by
  rw [simulateQ_map, realize_lift, ShrincsPrivateSigning.realize_sign]
  simp only [rawPrograms, ShrincsSplitGame.rawPrograms, liftM_map]

/-- Every adaptive query preserves its response and its signing-log entry. -/
theorem realize_handler (key : SecretKey) (q : (World + SigningSpec sizes).Domain) :
    simulateQ (realize key) ((handlers q).run) = (rawHandlers key q).run := by
  cases q with
  | inl q =>
      simp [handlers, rawHandlers, QueryImpl.liftTarget,
        QueryImpl.ofLift, WriterT.run_liftM, realize_forward]
      rfl
  | inr message =>
      simp only [handlers, rawHandlers, QueryImpl.add_apply_inr,
        signingOracle, ShrincsSecurityGame.signingOracle]
      exact realize_logged (spec := SigningSpec sizes) key
        (fun m => some <$> (liftM (ShrincsPrivateSigning.sign m) :
          SplitProgram ShrincsCompact.Signature))
        (fun m => (liftM (rawPrograms .sign (key, m)) :
          OracleComp World (Option ShrincsCompact.Signature)))
        (fun m => realize_response key m) message

theorem realize_interaction {α : Type} (key : SecretKey)
    (adversary : OracleComp (World + SigningSpec sizes) α) :
    simulateQ (realize key) ((simulateQ handlers adversary).run) =
      (simulateQ (rawHandlers key) adversary).run := by
  induction adversary using OracleComp.inductionOn with
  | pure value => simp
  | query_bind q next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
      rw [realize_handler]
      apply bind_congr
      intro result
      rw [simulateQ_map, ih]

/-- Key generation, adaptive signing and final verification use one split cache.
Strong freshness and the lifetime cap are the contract's original predicates. -/
def game (adversary : Adversary sizes) : SplitProgram Bool := do
  let pk ← liftM ShrincsPrivateSigning.keygen
  let (final, log) ← (simulateQ handlers (adversary pk)).run
  let some ⟨message, signature⟩ := final | return false
  let accepted ← liftM (ShrincsPrivateSigning.verify message pk signature)
  return decide log.WithinLifetime && (accepted && decide (¬ log.Contains message signature))

abbrev rawGame := ShrincsSplitGame.rawGame ShrincsMachine.publicSeed

/-- Exact computation equality, including oracle query order and multiplicity. -/
theorem realize_game (key : SecretKey) (adversary : Adversary sizes) :
    simulateQ (realize key) (game adversary) = rawGame key adversary := by
  simp only [game, rawGame, ShrincsSplitGame.rawGame, ShrincsSplitGame.gameBody,
    simulateQ_bind, realize_lift, ShrincsPrivateSigning.realize_keygen,
    ShrincsSplitGame.rawPrograms, liftM_map, bind_map_left]
  apply bind_congr
  intro pk
  rw [realize_interaction]
  change _ = ((simulateQ (rawHandlers key) (adversary pk)).run >>= _)
  apply bind_congr
  intro result
  rcases result with ⟨final, log⟩
  cases final with
  | none => simp
  | some forgery =>
      cases forgery with
      | signature message signature =>
          simp only [simulateQ_bind, realize_lift, ShrincsPrivateSigning.realize_verify,
            ShrincsSecurityGame.checkForgery, ShrincsSplitGame.rawPrograms,
            liftM_bind, liftM_pure, bind_map_left, bind_assoc, pure_bind, simulateQ_pure]
          apply bind_congr
          intro accepted
          cases accepted <;> rfl

end ShrincsGolfCandidate.ShrincsPrivateGame
#print axioms ShrincsGolfCandidate.ShrincsPrivateGame.realize_interaction
#print axioms ShrincsGolfCandidate.ShrincsPrivateGame.realize_game
