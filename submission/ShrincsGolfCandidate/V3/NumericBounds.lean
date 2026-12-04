import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
namespace ShrincsGolfCandidate.V3.NumericBounds
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem log_two_upper : Real.log 2 < 0.6931471808 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).2
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.6931471808) 14)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]
theorem exp_neg_one_upper : Real.exp (-1) < 0.3678794412 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 16)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]
end ShrincsGolfCandidate.V3.NumericBounds
