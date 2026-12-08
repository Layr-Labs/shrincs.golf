import ShrincsGolfCandidate.S2795.RedDetMain
import ShrincsGolfCandidate.S2795.BudF

/-!
# Lemma 10 without hypotheses (`RedDet.lean`)

`experiment_le_det`: the real game against the detached game of `RedDetDef.lean`. Loss: the factor `BIAS = 1 + 2^-80`, and `2^-146` for the signer's caps.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Budgets (Sizes95 idealProgram signsAll eval_signsAll probEvent_eager)
open ShrincsGolfCandidate.S2795.Transfer (experiment)
open scoped ENNReal

/-- **Lemma 9**: at most `2^-146`. -/
theorem signerCap : SignerCap ((2 : ℝ≥0∞) ^ 146)⁻¹ := fun sk => by
  classical
  rw [← probEvent_eq_eq_probOutput, probEvent_eager (signsAll sk) _ (Budgets.footprint (signsAll sk) ∪ BudF.Qhi) Finset.subset_union_left, BudF.pr_tableDraw]
  refine (BudF.pr_mono fun g hg => ?_).trans (BudF.caps_le _ Finset.subset_union_right sk)
  by_contra hn
  push Not at hn
  have := (eval_signsAll _ sk).2 fun m => Option.isSome_iff_ne_none.2 (hn m).1
  rw [hg] at this; cases this

/-- **Lemma 10.** -/
theorem experiment_le_det (adv : Adversary Sizes95) (Q : Nat) : Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
    BIAS * Pr[fun x => DetWin x.1 x.2.1 x.2.2 | detExp Q adv] + ((2 : ℝ≥0∞) ^ 146)⁻¹ := real_le_det signerCap adv Q

end ShrincsGolfCandidate.S2795.Red
