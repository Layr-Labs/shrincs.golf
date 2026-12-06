import ShrincsGolfCandidate.Fable.T1.PairContinuationV5
import ShrincsGolfCandidate.RhoB2.PairPmfV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.SemBridge

/-! Direct fixed-point evaluation of the two-owner continuation. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ (divCeil_spec)
open ShrincsGolfCandidate.RhoB2.DeBruijn (pairAverage pairAverage_const_eq_sum pairPmf)
open scoped BigOperators

def fastChoose (n i : ℕ) : ℕ := n.descFactorial i / i.factorial

theorem fastChoose_eq (n i : ℕ) : fastChoose n i = n.choose i := by
  rw [fastChoose, Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.factorial_pos _)]

def pairMassNum (d n i j : ℕ) : ℕ :=
  fastChoose n i * fastChoose (n - i) j * (d - 2) ^ (n - i - j)

theorem pairPmf_eq_num (d n i j : ℕ) (hd : 2 ≤ d) :
    pairPmf (1 / (d : ℚ)) n i j = (pairMassNum d n i j : ℚ) / (d : ℚ) ^ n := by
  have hpos : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  by_cases hn : i + j ≤ n
  · have hm : 1 - 2 * (1 / (d : ℚ)) = ((d : ℚ) - 2) / d := by field_simp
    rw [pairPmf, hm, pairMassNum, fastChoose_eq, fastChoose_eq]
    push_cast [Nat.cast_sub hd]
    rw [div_pow, div_pow, div_pow]
    simp only [one_pow, div_eq_mul_inv, one_mul, ← inv_pow]
    have he : ((d : ℚ)⁻¹) ^ (n - i - j) * ((d : ℚ)⁻¹) ^ i * ((d : ℚ)⁻¹) ^ j = ((d : ℚ)⁻¹) ^ n := by
      rw [← pow_add, ← pow_add, show n - i - j + i + j = n by omega]
    calc
      _ = ((n.choose i : ℚ) * ((n - i).choose j : ℚ) * ((d : ℚ) - 2) ^ (n - i - j)) *
          (((d : ℚ)⁻¹) ^ (n - i - j) * ((d : ℚ)⁻¹) ^ i * ((d : ℚ)⁻¹) ^ j) := by ring
      _ = _ := by rw [he]
  · have hz : n.choose i = 0 ∨ (n - i).choose j = 0 := by
      by_cases hi : n < i
      · exact Or.inl (Nat.choose_eq_zero_of_lt hi)
      · exact Or.inr (Nat.choose_eq_zero_of_lt (by omega))
    rcases hz with h | h <;> simp [pairPmf, pairMassNum, fastChoose_eq, h]

theorem pairMassNum_marginal (d n i : ℕ) (hd : 2 ≤ d) :
    (∑ j ∈ Finset.range (n + 1), pairMassNum d n i j) =
      n.choose i * (d - 1) ^ (n - i) := by
  have hsub : Finset.range (n - i + 1) ⊆ Finset.range (n + 1) := by
    intro j hj
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ (Nat.sub_le n i)))
  have hz : ∀ j ∈ Finset.range (n + 1), j ∉ Finset.range (n - i + 1) → pairMassNum d n i j = 0 := by
    intro j _ hj
    have hj' : n - i < j := by simpa [not_lt] using hj
    simp [pairMassNum, fastChoose_eq, Nat.choose_eq_zero_of_lt hj']
  rw [← Finset.sum_subset hsub hz]
  simp only [pairMassNum, fastChoose_eq, mul_assoc, ← Finset.mul_sum]
  apply congrArg (n.choose i * ·)
  have he := add_pow (1 : ℕ) (d - 2) (n - i)
  rw [show 1 + (d - 2) = d - 1 by omega] at he
  simp only [one_pow, one_mul] at he
  rw [he]
  exact Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _

theorem pairMassNum_total (d n : ℕ) (hd : 2 ≤ d) :
    (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), pairMassNum d n i j) = d ^ n := by
  simp only [pairMassNum_marginal d n _ hd]
  have he := add_pow (1 : ℕ) (d - 1) n
  rw [show 1 + (d - 1) = d by omega] at he
  simp only [one_pow, one_mul] at he
  rw [he]
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

def convolutionNum (d n : ℕ) (V : PairValues) (a b : ℕ) : ℕ :=
  ((List.range (n + 1)).map fun i =>
    ((List.range (n + 1)).map fun j => pairMassNum d n i j * value2 V (a + i) (b + j)).sum).sum

theorem convolutionNum_eq (d n : ℕ) (V : PairValues) (a b : ℕ) :
    convolutionNum d n V a b =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), pairMassNum d n i j * value2 V (a + i) (b + j) := by
  have h (f : ℕ → ℕ) : ((List.range (n + 1)).map f).sum = ∑ i : Fin (n + 1), f i.val := by
    rw [← ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.finset_sum_range_list]
    exact (Fin.sum_univ_eq_sum_range f (n + 1)).symm
  simp only [convolutionNum, h]

/-- Sum the independent entries exactly and round just once at the end. -/
def convolutionValue (d n : ℕ) (V : PairValues) (a b : ℕ) : ℕ :=
  ceilDiv (convolutionNum d n V a b) (d ^ n)

theorem convolution_raw (d n : ℕ) (hd : 2 ≤ d) (V : PairValues) (a b : ℕ) :
    pairAverage n (fun _ => 1 / (d : ℚ)) (fun x y => (value2 V (a + x) (b + y) : ℚ) / scale) =
      ((convolutionNum d n V a b : ℚ) / (d : ℚ) ^ n) / scale := by
  rw [pairAverage_const_eq_sum]
  simp_rw [pairPmf_eq_num d _ _ _ hd]
  rw [convolutionNum_eq]
  push_cast
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem convolution_bounds (d n : ℕ) (hd : 2 ≤ d) (V : PairValues) (a b : ℕ) :
    pairAverage n (fun _ => 1 / (d : ℚ)) (fun x y => (value2 V (a + x) (b + y) : ℚ) / scale) ≤
      (convolutionValue d n V a b : ℚ) / scale := by
  rw [convolution_raw d n hd]
  have hd' : 0 < d := by omega
  have h := divCeil_spec (convolutionNum d n V a b) (d ^ n) (pow_pos hd' _)
  rw [Nat.cast_pow] at h
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Rounding the full expectation once is bounded by the recurrence that
    rounds after each prior. -/
theorem convolutionValue_le_iter (d n : ℕ) (hd : 2 ≤ d) (V : PairValues) (a b : ℕ) :
    convolutionValue d n V a b ≤ value2 (iter (addPair d) n V) a b := by
  let w := convolutionNum d n V a b
  let t := value2 (iter (addPair d) n V) a b
  let s := d ^ n
  have hpos : 0 < s := pow_pos (by omega) _
  have hscale : 0 < (scale : ℚ) := by unfold scale; positivity
  have h := iter_addPair_bounds d hd n V a b
  rw [convolution_raw d n hd] at h
  have hr : ((w : ℚ) / (s : ℚ)) / scale ≤ (t : ℚ) / scale := by
    simpa only [s, w, t, Nat.cast_pow] using h
  have ht := (div_le_div_iff_of_pos_right hscale).mp hr
  have hs : (0 : ℚ) < s := by exact_mod_cast hpos
  have hw : w ≤ t * s := by exact_mod_cast (div_le_iff₀ hs).mp ht
  change (w + s - 1) / s ≤ t
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul hpos, Nat.succ_mul]
  omega

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
