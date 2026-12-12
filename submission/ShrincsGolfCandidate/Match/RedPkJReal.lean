import ShrincsGolfCandidate.Match.RedBillDet7
import ShrincsGolfCandidate.Match.RedPkJMain
import ShrincsGolfCandidate.Match.RedPkD2

/-!
# The real game against the detached game (`PkJReal.lean`)

`real_le_planted` is P4 for any game, from package D. `real_le_det` is G1 of `BillDet.lean`.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkJ

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Security (ofQ)
open ShrincsGolfCandidate.S2795.Red (BIAS)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw)

theorem real_le_planted : RealLePlanted := fun p D hD E => by
  have := PkACD.finite_prfTab
  rw [PkACD.shared_planted plan p D hD E]
  simp only [probEvent_bind_eq_expectedValue]
  exact PkACD.tab_le_plant prfPlant_surj fun sk t => expectedValue (tableDraw D) fun g => Pr[E | simulateQ (fixed (planted sk t (extend D ∅ g))) (p sk)]

/-- G1. **The real game against the detached game.** -/
theorem real_le_det (adv : Adversary Sizes69) (Q : Nat) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment Red.idealProgram adv] ≤
    BIAS * (Pr[fun x => ((Struck x.1 x.2.1 x.2.2 ∨ J8.RootHit x.1 x.2.2.checks) ∨ SynHit x.1 x.2.2.checks) ∨ HWin x.1 x.2.1 x.2.2 | detExp Q adv] + ofQ (33 / 10 / 2 ^ 130)) + ofQ (1 / 2 ^ 128) :=
  real_le_det_of real_le_planted adv Q

end ShrincsGolfCandidate.S2769.Red.PkJ
