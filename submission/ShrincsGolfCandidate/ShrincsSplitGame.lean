import ShrincsGolfCandidate.ShrincsSplitSigning
import ShrincsGolfCandidate.ShrincsSecurityGame

/-!
# The adaptive signing game over the split randomizer interface

The randomizer key is absent from the split game. Realization reconnects each
internal request to its keyed raw frame while preserving the attacker's view
and the exact signing log.
-/

namespace ShrincsGolfCandidate.ShrincsSplitGame

open ShrincsGolf OracleComp OracleSpec
open ShrincsRandomizerCoupling ShrincsRandomizerEncoding

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1024

abbrev sizes := ShrincsContract.sizes
abbrev SplitProgram := OracleComp SplitWorld

def realize (key : BitVec 128) : QueryImpl SplitWorld (OracleComp World) :=
  QueryImpl.ofLift unifSpec (OracleComp World) +
    (ShrincsSplitSigning.realize key).liftTarget (OracleComp World)

def forward : QueryImpl World SplitProgram :=
  QueryImpl.ofLift unifSpec SplitProgram +
    (fun q : Query => (query (spec := SplitWorld) (.inr (.inl q)) : SplitProgram (BitVec 256)))

theorem realize_lift {α : Type} (key : BitVec 128)
    (program : OracleComp SplitSpec α) :
    simulateQ (realize key) (liftM program : SplitProgram α) =
      (liftM (simulateQ (ShrincsSplitSigning.realize key) program) : OracleComp World α) := by
  rw [realize, QueryImpl.simulateQ_add_liftM_right, simulateQ_liftTarget]

theorem realize_forward (key : BitVec 128) (q : World.Domain) :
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

def signingOracle (publicSeed : ShrincsSha2.Node) (seed : BitVec 128) :
    QueryImpl (SigningSpec sizes) (WriterT (SigningLog sizes) SplitProgram) :=
  QueryImpl.withLogging fun message =>
    some <$> (liftM (ShrincsSplitSigning.sign publicSeed seed message) :
      SplitProgram ShrincsCompact.Signature)

def handlers (publicSeed : ShrincsSha2.Node) (seed : BitVec 128) :
    QueryImpl (World + SigningSpec sizes) (WriterT (SigningLog sizes) SplitProgram) :=
  forward.liftTarget (WriterT (SigningLog sizes) SplitProgram) + signingOracle publicSeed seed

def rawPrograms (publicSeed : ShrincsSha2.Node) : ShrincsSecurityGame.Programs sizes
  | .keygen, secret => some <$> ShrincsRawOracle.keygen publicSeed secret
  | .sign, (secret, message) => some <$> ShrincsRawOracle.sign publicSeed secret message
  | .verify, (message, pk, signature) =>
      (fun accepted => if accepted then some () else none) <$>
        ShrincsRawOracle.verify publicSeed message pk signature

theorem rawPrograms_eq (publicSeed : ShrincsSha2.Node) :
    rawPrograms publicSeed = ShrincsContract.program publicSeed := by
  funext program input
  cases program <;> simp only [rawPrograms, ShrincsContract.program, map_eq_bind_pure_comp] <;> rfl

def rawHandlers (publicSeed : ShrincsSha2.Node) (seed key : BitVec 128) :
    QueryImpl (World + SigningSpec sizes)
      (WriterT (SigningLog sizes) (OracleComp World)) :=
  QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    ShrincsSecurityGame.signingOracle (rawPrograms publicSeed) (ShrincsSecretSampling.join seed key)

theorem realize_logged {ι : Type} {spec : OracleSpec ι} (key : BitVec 128)
    (source : QueryImpl spec SplitProgram) (target : QueryImpl spec (OracleComp World))
    (eq_response : ∀ q, simulateQ (realize key) (source q) = target q) (q : spec.Domain) :
    simulateQ (realize key) ((QueryImpl.withLogging source q).run) =
      (QueryImpl.withLogging target q).run := by
  rw [QueryImpl.run_withLogging_apply, QueryImpl.run_withLogging_apply]
  simp only [simulateQ_bind, simulateQ_pure, eq_response]

theorem realize_response (publicSeed : ShrincsSha2.Node) (seed key : BitVec 128)
    (message : Message) :
    simulateQ (realize key)
      (some <$> (liftM (ShrincsSplitSigning.sign publicSeed seed message) :
        SplitProgram ShrincsCompact.Signature)) =
      (liftM (rawPrograms publicSeed .sign (ShrincsSecretSampling.join seed key, message)) :
        OracleComp World (Option ShrincsCompact.Signature)) := by
  rw [simulateQ_map, realize_lift, ShrincsSplitSigning.realize_sign]
  simp only [rawPrograms, liftM_map]

/-- One query preserves both the response and its signing-log entry. -/
theorem realize_handler (publicSeed : ShrincsSha2.Node) (seed key : BitVec 128)
    (q : (World + SigningSpec sizes).Domain) :
    simulateQ (realize key) ((handlers publicSeed seed q).run) =
      (rawHandlers publicSeed seed key q).run := by
  cases q with
  | inl q =>
      simp [handlers, rawHandlers, QueryImpl.liftTarget,
        QueryImpl.ofLift, WriterT.run_liftM, realize_forward]
      rfl
  | inr message =>
      simp only [handlers, rawHandlers, QueryImpl.add_apply_inr,
        signingOracle, ShrincsSecurityGame.signingOracle]
      exact realize_logged (spec := SigningSpec sizes) key
        (fun m => some <$> (liftM (ShrincsSplitSigning.sign publicSeed seed m) :
          SplitProgram ShrincsCompact.Signature))
        (fun m => (liftM (rawPrograms publicSeed .sign
          (ShrincsSecretSampling.join seed key, m)) :
            OracleComp World (Option ShrincsCompact.Signature)))
        (fun m => realize_response publicSeed seed key m) message

/-- The entire adaptive interaction preserves the log, not only its result. -/
theorem realize_interaction {α : Type} (publicSeed : ShrincsSha2.Node)
    (seed key : BitVec 128) (adversary : OracleComp (World + SigningSpec sizes) α) :
    simulateQ (realize key) ((simulateQ (handlers publicSeed seed) adversary).run) =
      (simulateQ (rawHandlers publicSeed seed key) adversary).run := by
  induction adversary using OracleComp.inductionOn with
  | pure value => simp
  | query_bind q next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
      rw [realize_handler]
      apply bind_congr
      intro result
      rw [simulateQ_map, ih]

/-- A game with a fixed first secret half; its randomizer key is abstracted
by the split interface and is not an argument to the game. -/
def game (publicSeed : ShrincsSha2.Node) (seed : BitVec 128)
    (adversary : Adversary sizes) : SplitProgram Bool := do
  let pk ← liftM (ShrincsSplitSigning.keygen publicSeed seed)
  let (final, log) ← (simulateQ (handlers publicSeed seed) (adversary pk)).run
  let some (.signature message signature) := final | return false
  let accepted ← liftM (ShrincsSplitSigning.verify publicSeed message pk signature)
  return decide log.WithinLifetime && (accepted && decide (¬ log.Contains message signature))

/-- The contract's functional game with its initial secret already chosen. -/
def gameBody (programs : ShrincsSecurityGame.Programs sizes) (secret : SecretKey)
    (adversary : Adversary sizes) : OracleComp World Bool := do
  let some pk ← liftM (programs .keygen secret) | return false
  let (final, log) ← ShrincsSecurityGame.interact programs secret adversary pk
  let some forgery := final | return false
  let forged ← liftM (ShrincsSecurityGame.checkForgery programs pk log forgery)
  return decide log.WithinLifetime && forged

def rawGame (publicSeed : ShrincsSha2.Node) (secret : SecretKey)
    (adversary : Adversary sizes) : OracleComp World Bool :=
  gameBody (rawPrograms publicSeed) secret adversary

theorem game_samples_secret (programs : ShrincsSecurityGame.Programs sizes)
    (adversary : Adversary sizes) :
    ShrincsSecurityGame.game programs adversary =
      ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>=
        fun secret => gameBody programs secret adversary) := by
  simp only [ShrincsSecurityGame.game, gameBody]
  apply bind_congr
  intro secret
  apply bind_congr
  intro output
  cases output with
  | none => rfl
  | some pk =>
      apply bind_congr
      intro result
      rcases result with ⟨final, log⟩
      cases final <;> rfl

/-- Exact game equivalence for every first half, hidden key, and adaptive
adversary, preserving keygen, signing, verification and strong freshness. -/
theorem realize_game (publicSeed : ShrincsSha2.Node) (seed key : BitVec 128)
    (adversary : Adversary sizes) :
    simulateQ (realize key) (game publicSeed seed adversary) =
      rawGame publicSeed (ShrincsSecretSampling.join seed key) adversary := by
  simp only [game, rawGame, gameBody, simulateQ_bind, realize_lift,
    ShrincsSplitSigning.realize_keygen, rawPrograms, liftM_map, bind_map_left]
  apply bind_congr
  intro pk
  rw [realize_interaction]
  change _ = ((simulateQ (rawHandlers publicSeed seed key) (adversary pk)).run >>= _)
  apply bind_congr
  intro result
  rcases result with ⟨final, log⟩
  cases final with
  | none => simp
  | some forgery =>
      cases forgery with
      | signature message signature =>
          simp only [simulateQ_bind, realize_lift, ShrincsSplitSigning.realize_verify,
            ShrincsSecurityGame.checkForgery, rawPrograms,
            liftM_bind, liftM_pure, bind_map_left, bind_assoc, pure_bind, simulateQ_pure]
          apply bind_congr
          intro accepted
          cases accepted <;> rfl

/-- The fixed-secret body is the actual contract-indexed functional game. -/
theorem contract_samples_secret (publicSeed : ShrincsSha2.Node)
    (adversary : Adversary sizes) :
    ShrincsSecurityGame.game (ShrincsContract.program publicSeed) adversary =
      ((liftM ($ᵗ SecretKey : ProbComp SecretKey) : OracleComp World SecretKey) >>=
        fun secret => rawGame publicSeed secret adversary) := by
  rw [← rawPrograms_eq]
  exact game_samples_secret (rawPrograms publicSeed) adversary

end ShrincsGolfCandidate.ShrincsSplitGame
#print axioms ShrincsGolfCandidate.ShrincsSplitGame.realize_interaction
#print axioms ShrincsGolfCandidate.ShrincsSplitGame.realize_game
#print axioms ShrincsGolfCandidate.ShrincsSplitGame.game_samples_secret

#print axioms ShrincsGolfCandidate.ShrincsSplitGame.contract_samples_secret
