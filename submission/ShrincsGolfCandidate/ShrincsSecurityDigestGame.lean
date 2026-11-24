import ShrincsGolfCandidate.ShrincsSecurityDigestHistory
import ShrincsGolfCandidate.ShrincsPrivateExperiment

/-! Mark each adjacent randomizer and H_msg pair in the actual split signing game,
including calls made while responding to an adaptive adversary. -/
namespace ShrincsGolfCandidate.ShrincsSecurityDigestGame
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev PairSpec := (ShrincsSha2.Node × Message) →ₒ (BitVec 256 × BitVec 256)
abbrev Marked := SplitWorld + PairSpec
abbrev Program := OracleComp Marked

def world {α : Type} (p : OracleComp SplitWorld α) : Program α :=
  simulateQ (fun q => (query (spec := Marked) (.inl q) : Program (SplitWorld.Range q))) p

def raw {α : Type} (program : OracleComp SplitSpec α) : Program α :=
  world (liftM program : OracleComp SplitWorld α)

def pairActual (key : ShrincsSha2.Node × Message) : OracleComp SplitWorld (BitVec 256 × BitVec 256) := do
  let r ← query (spec := SplitWorld) (.inr (.inr (.inr key.2)))
  let d ← query (spec := SplitWorld) (.inr (.inl (ShrincsSecurityDigestPrior.request key.1 key.2 r)))
  return (r,d)

def realize : QueryImpl Marked (OracleComp SplitWorld) :=
  QueryImpl.ofLift SplitWorld (OracleComp SplitWorld) + pairActual

theorem erase_world {α : Type} (p : OracleComp SplitWorld α) :
    simulateQ realize (world p) = p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [world]
  | query_bind q k ih =>
    simp only [world, simulateQ_bind]
    change (liftM (SplitWorld.query q) >>= _) = _
    apply bind_congr
    exact ih

theorem realize_pair (key : ShrincsSha2.Node × Message) :
    realize (.inr key) = pairActual key := rfl

theorem erase_raw {α : Type} (p : OracleComp SplitSpec α) :
    simulateQ realize (raw p) = (liftM p : OracleComp SplitWorld α) := erase_world _

def sign (m : Message) : Program ShrincsCompact.Signature := do
  let root ← raw ShrincsPrivateSigning.root
  let row ← query (spec := Marked) (.inr (root,m))
  raw (ShrincsSecuritySignerDigest.afterDigest row.1 row.2)

theorem erase_sign (m : Message) : simulateQ realize (sign m) =
    (liftM (ShrincsPrivateSigning.sign m) : OracleComp SplitWorld _) := by
  simp only [sign, simulateQ_bind, erase_raw, simulateQ_HasQuery_query,
    realize_pair, pairActual, bind_assoc, pure_bind,
    ShrincsSecuritySignerDigest.sign_prefix, liftM_bind]
  rfl

def forward : QueryImpl World Program := fun q => world (ShrincsPrivateGame.forward q)

def signingOracle : QueryImpl (SigningSpec ShrincsPrivateGame.sizes)
    (WriterT (SigningLog ShrincsPrivateGame.sizes) Program) :=
  QueryImpl.withLogging fun m => some <$> sign m

def handlers : QueryImpl (World + SigningSpec ShrincsPrivateGame.sizes)
    (WriterT (SigningLog ShrincsPrivateGame.sizes) Program) :=
  forward.liftTarget (WriterT (SigningLog ShrincsPrivateGame.sizes) Program) + signingOracle

theorem erase_handler (q : (World + SigningSpec ShrincsPrivateGame.sizes).Domain) :
    simulateQ realize ((handlers q).run) = (ShrincsPrivateGame.handlers q).run := by
  cases q with
  | inl q =>
    simp [handlers, ShrincsPrivateGame.handlers, QueryImpl.liftTarget, WriterT.run_liftM, forward, erase_world]
    try rfl
  | inr m =>
    simp only [handlers, ShrincsPrivateGame.handlers, signingOracle, ShrincsPrivateGame.signingOracle,
      QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply, simulateQ_bind,
      simulateQ_map, simulateQ_pure]
    rw [erase_sign m]

theorem erase_interaction {α : Type} (a : OracleComp (World + SigningSpec ShrincsPrivateGame.sizes) α) :
    simulateQ realize ((simulateQ handlers a).run) = (simulateQ ShrincsPrivateGame.handlers a).run := by
  induction a using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind]
    rw [erase_handler]
    apply bind_congr
    intro res
    rw [simulateQ_map, ih]

def game (adversary : Adversary ShrincsPrivateGame.sizes) : Program Bool := do
  let pk ← raw ShrincsPrivateSigning.keygen
  let (final, log) ← (simulateQ handlers (adversary pk)).run
  let some ⟨m,sig⟩ := final | return false
  let accepted ← raw (ShrincsPrivateSigning.verify m pk sig)
  return decide log.WithinLifetime && (accepted && decide (¬ log.Contains m sig))

/-- Exact free oracle syntax after erasure, against the full adaptive candidate
game, its original freshness predicate, and its original lifetime. -/
theorem erase_game (a : Adversary ShrincsPrivateGame.sizes) :
    simulateQ realize (game a) = ShrincsPrivateGame.game a := by
  simp only [game, ShrincsPrivateGame.game, simulateQ_bind, erase_raw, erase_interaction]
  apply bind_congr
  intro pk
  apply bind_congr
  rintro ⟨final,log⟩
  cases final with
  | none => simp only [simulateQ_pure]
  | some forgery => cases forgery; simp only [simulateQ_bind, erase_raw, simulateQ_pure]

end ShrincsGolfCandidate.ShrincsSecurityDigestGame
#print axioms ShrincsGolfCandidate.ShrincsSecurityDigestGame.erase_game
