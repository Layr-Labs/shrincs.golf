import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Arithmetic of the V5 security budget at the capped load. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.MaxFormBudget

/-- Acceptance probability of a uniform digest answer. -/
noncomputable def acceptance : ℝ :=
  (54398976 * 10467 * 11723239 * 1120 ^ 9 * 111669149696) / 2 ^ 207

/-- Upper bound on the mean coverage at the path-rejection instance threshold. -/
noncomputable def meanBound : ℝ := 430668371833720 / 2 ^ 160

/-- Variance allowance for the capped-load two-target certificate. -/
noncomputable def varianceBound : ℝ := (316 / 1000) * meanBound ^ 2

/-- The non-digest per-query bound, including the reduction bias. -/
noncomputable def siteCost : ℝ := (2 ^ 58 + 67) / (67 * 2 ^ 179)

/-- Upper bound for the mean of the maximum of the two per-query bounds. -/
noncomputable def maxFormBound : ℝ := (99605 / 100000) / 2 ^ 127

noncomputable def secondMomentBound : ℝ := varianceBound + meanBound ^ 2

noncomputable def errorBound : ℝ := 2 * (2 ^ 160)⁻¹ + (2 ^ 135)⁻¹

theorem max_form_le :
    (siteCost + acceptance * meanBound +
      √(acceptance ^ 2 * varianceBound + (siteCost - acceptance * meanBound) ^ 2)) / 2 ≤
      maxFormBound := by
  let s := 2 * maxFormBound - siteCost - acceptance * meanBound
  have hs0 : 0 ≤ s := by
    norm_num [s, maxFormBound, siteCost, acceptance, meanBound]
  have hsq : acceptance ^ 2 * varianceBound + (siteCost - acceptance * meanBound) ^ 2 ≤ s ^ 2 := by
    norm_num [s, maxFormBound, siteCost, acceptance, meanBound, varianceBound]
  have hs := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hs0)
  dsimp only [s] at hs
  linarith

set_option exponentiation.threshold 512 in
theorem per_query_budget :
    maxFormBound + ((2 : ℝ) ^ 367)⁻¹ +
      ((2 : ℝ) ^ 80)⁻¹ * ((2 : ℝ) ^ 96)⁻¹ * (1 + 2 ^ 31) +
      2 ^ 80 * secondMomentBound + errorBound ≤ ((2 : ℝ) ^ 127)⁻¹ := by
  norm_num [maxFormBound, secondMomentBound, varianceBound, meanBound, errorBound]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.MaxFormBudget
