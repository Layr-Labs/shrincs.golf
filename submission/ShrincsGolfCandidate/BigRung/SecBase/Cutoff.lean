import ShrincsGolfCandidate.ShrincsQueryCutoff
import ShrincsGolfCandidate.BigRung.SecBase.Game
import VCVio.EvalDist.Expectation
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.Constructions.SampleableType
import VCVio.OracleComp.HasQuery.Morphism
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
/- Re-rooted copy of the reference module `ShrincsSecurityCutoff` (calc/infra/reroot.py); see big/PROGRESS-INFRA.md. -/

/-!
# Exact cutoff at the contest experiment boundary

The shared random-oracle cache, every honest and adversarial hash call, and
free coin queries are the contract's own definitions. Stopping the proof
experiment before call `Q + 1` preserves exactly its winning probability
within `Q` calls. This is proof instrumentation, not a change to the signer,
verifier, adversary interface or contract.
-/

namespace ShrincsGolfCandidate.BigRung.SecBase.Cutoff

open LegacyGolf OracleComp OracleSpec ShrincsQueryCutoff

set_option backward.isDefEq.respectTransparency false

theorem run_counted {α : Type} (program : OracleComp World α)
    (cache : QueryCache HashSpec) :
    (fun result => (result.1, result.2.1)) <$>
      run ShrincsTranscript.shared hashCost program cache =
        (simulateQ countedOracle program).run.run' cache := by
  simp only [run, countedOracle, ShrincsTranscript.shared,
    StateT.run'_eq, Functor.map_map]
  rfl

/-- The same event equivalence for every adaptive world program, retaining
the exact counter on both sides. -/
theorem win_within_budget (program : OracleComp World Bool) (budget : Nat)
    (cache : QueryCache HashSpec) :
    Pr[fun result => result.1 = some true |
      run ShrincsTranscript.shared hashCost (cut hashCost program budget) cache] =
    Pr[fun result => result.1 = true ∧ result.2 ≤ budget |
      (simulateQ countedOracle program).run.run' cache] := by
  rw [← run_counted, probEvent_map]
  have h := cut_event ShrincsTranscript.shared hashCost program budget cache
    (fun won _ _ => won = true)
  convert h using 1
  · congr 1
    funext result
    cases result.1 <;> simp
  · rfl

/-- Functional-game specialization; no machine refinement is assumed. -/
theorem functional_game {sizes : Sizes} (programs : ShrincsGolfCandidate.BigRung.SecBase.Game.Programs sizes)
    (adversary : Adversary sizes) (budget : Nat) :
    Pr[fun result => result.1 = some true |
      run ShrincsTranscript.shared hashCost
        (cut hashCost (ShrincsGolfCandidate.BigRung.SecBase.Game.game programs adversary) budget) ∅] =
    Pr[fun result => result.1 = true ∧ result.2 ≤ budget |
      ShrincsGolfCandidate.BigRung.SecBase.Game.experiment programs adversary] :=
  win_within_budget _ _ _

/-- Direct specialization to the contract's actual machine game. It is valid
for every submission, regardless of whether it has a refinement proof. -/
theorem machine_game (submission : Submission)
    (adversary : Adversary submission.sizes) (budget : Nat) :
    Pr[fun result => result.1 = some true |
      run ShrincsTranscript.shared hashCost
        (cut hashCost (submission.game adversary) budget) ∅] =
    Pr[fun result => result.1 = true ∧ result.2 ≤ budget |
      submission.securityExperiment adversary] :=
  win_within_budget _ _ _

/-- Free private coins do not consume the cutoff's remaining budget. -/
theorem coin_cut {α : Type} (coin : unifSpec.Domain)
    (next : unifSpec.Range coin → OracleComp World α) (budget : Nat) :
    cut hashCost ((liftM (OracleSpec.query (spec := World) (.inl coin)) :
      OracleComp World (unifSpec.Range coin)) >>= next) budget =
    ((liftM (OracleSpec.query (spec := World) (.inl coin)) :
      OracleComp World (unifSpec.Range coin)) >>= fun answer =>
        cut hashCost (next answer) budget) := by
  rw [cut_query]
  simp [hashCost]

/-- No hash query is answered after exhaustion, even if it would be cached. -/
theorem exhausted_hash {α : Type} (request : Query)
    (next : BitVec 256 → OracleComp World α) :
    cut hashCost ((liftM (OracleSpec.query (spec := World) (.inr request)) :
      OracleComp World (BitVec 256)) >>= next) 0 = pure none := by
  rw [cut_query]
  simp [hashCost]

end ShrincsGolfCandidate.BigRung.SecBase.Cutoff

#print axioms ShrincsGolfCandidate.BigRung.SecBase.Cutoff.win_within_budget
#print axioms ShrincsGolfCandidate.BigRung.SecBase.Cutoff.functional_game
#print axioms ShrincsGolfCandidate.BigRung.SecBase.Cutoff.machine_game
