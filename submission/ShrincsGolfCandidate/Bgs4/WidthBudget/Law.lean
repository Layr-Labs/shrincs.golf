import ShrincsGolfCandidate.Bgs4.WidthBudget.Numeric
import ShrincsGolfCandidate.Bgs4.WidthBookCount
namespace ShrincsGolfCandidate.Bgs4.WidthBudget
open ShrincsGolf Budgets Codebook
open scoped ENNReal
open private card_decode_none_add_some from ShrincsGolfCandidate.Bgs4.Budgets
theorem loss (l : Nat) :
    failMass (WidthBook.decode l) = miss l := by
  unfold miss
  have hcard : Fintype.card {u : BitVec 256 // WidthBook.decode l u = none} =
      (2 ^ 128 - count l) * 2 ^ 128 := by
    have hadd := card_decode_none_add_some (WidthBook.decode l)
    have hsome : Fintype.card {u : BitVec 256 // (WidthBook.decode l u).isSome = true} =
        count l * 2 ^ 128 := by
      have h0 := WidthBook.card_decode l
      rw [← Fintype.card_subtype] at h0
      exact (Fintype.card_congr (Equiv.refl _)).trans h0
    rw [hsome] at hadd
    have hle : count l ≤ 2 ^ 128 := by unfold count; split_ifs <;> decide
    have hmul : (2 ^ 128 - count l) * 2 ^ 128 + count l * 2 ^ 128 = 2 ^ 256 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle, ← pow_add]
    exact Nat.add_right_cancel (hadd.trans hmul.symm)
  rw [failMass_eq_card_subtype, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 128 * (2 : ENNReal) ^ 128 := by
    rw [← pow_add]
  rw [h2, ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

end ShrincsGolfCandidate.Bgs4.WidthBudget
#print axioms ShrincsGolfCandidate.Bgs4.WidthBudget.loss
