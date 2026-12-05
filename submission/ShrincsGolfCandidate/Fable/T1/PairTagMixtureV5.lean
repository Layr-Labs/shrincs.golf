import ShrincsGolfCandidate.Fable.T1.PairDP
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.PairTransitionsV5

/-! Fixed-point bounds for the target-tag mixture. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

open ShrincsGolfCandidate.Bgs4.Ext2899.D180 (tag_mixture_le)
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ (divCeil_spec)

theorem mixture_bounds (d yes no : ℕ) (hd : 1 ≤ d) :
    (1 / (d : ℚ)) * ((yes : ℚ) / scale) + (1 - 1 / (d : ℚ)) * ((no : ℚ) / scale) ≤
      (mixture d yes no : ℚ) / scale := by
  have hr := divCeil_spec (yes + (d - 1) * no) d hd
  have hp : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hs : (0 : ℚ) ≤ scale := by positivity
  calc
    _ = (((yes + (d - 1) * no : ℕ) : ℚ) / d) / scale := by
      push_cast [Nat.cast_sub hd]
      field_simp [hp]
    _ ≤ _ := div_le_div_of_nonneg_right hr hs

theorem tagMixture_bounds (s aligned separate : ℕ) (p : ℚ)
    (hp : 0 ≤ p) (hInitial : s = 0 → p = 1 / 5) (hLater : s ≠ 0 → p ≤ 1 / 4) :
    p * ((aligned : ℚ) / scale) + (1 - p) * ((separate : ℚ) / scale) ≤
      (tagMixture s aligned separate : ℚ) / scale := by
  by_cases hs : s = 0
  · rw [hInitial hs, tagMixture, if_pos hs]
    exact mixture_bounds 5 aligned separate (by decide)
  · rw [tagMixture, if_neg hs]
    refine (tag_mixture_le p ((aligned : ℚ) / scale) ((separate : ℚ) / scale) hp (hLater hs)).trans ?_
    apply max_le
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast le_max_left separate (mixture 4 aligned separate)
    · calc
        _ = (1 / 4 : ℚ) * ((aligned : ℚ) / scale) + (1 - 1 / 4) * ((separate : ℚ) / scale) := by ring
        _ ≤ (mixture 4 aligned separate : ℚ) / scale := mixture_bounds 4 aligned separate (by decide)
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast le_max_right separate (mixture 4 aligned separate)

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
