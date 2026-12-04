import ShrincsGolfCandidate.Wct5.Budgets

namespace ShrincsGolfCandidate.Wct5.BipNumeric
open ShrincsGolf Wire Codebook Budgets
open scoped ENNReal BigOperators
open private fts_fail_bound from ShrincsGolfCandidate.Wct5.Budgets

theorem worst (l : Fin 5) : failMass (decodeWots l.val) ≤ failMass (decodeWots 1) := by
  rw [failMass_decodeWots, failMass_decodeWots]
  apply ENNReal.div_le_div_right
  apply Nat.cast_le.mpr
  apply Nat.sub_le_sub_left
  fin_cases l <;> unfold WOTS_GOOD_NUM nHt N_HT_495 N_HT_496 N_HT_497 <;> norm_num

theorem total_budget :
    (2:ENNReal)^256 * failMass decodeHMsg ^ M_FTS +
      ((∑ idx : HtPos, failMass (decodeWots idx.1.val)^M_WOTS) +
       (2:ENNReal)^68 * failMass (decodeWots 1) ^ 9371648) ≤ FAILURE := by
  refine (add_le_add fts_fail_bound (add_le_add bip_raw_sum bip_grid_bound)).trans ?_
  have hr : (1:ℝ)/2^131 + (1/2^131+1/2^129) ≤ 1/2^128 := by norm_num
  have he := ENNReal.ofReal_le_ofReal hr
  have hf (n : Nat) : ENNReal.ofReal (1 / (2:ℝ)^n) = 1 / (2:ENNReal)^n := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)] at he
  simpa only [hf,FAILURE] using he

end ShrincsGolfCandidate.Wct5.BipNumeric
