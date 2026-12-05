import ShrincsGolfCandidate.Fable.T1.PairCappedConvolutionV5

/-! Capped convolution for a weighted cold transition. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ (divCeil_spec)
open ShrincsGolfCandidate.RhoB2.DeBruijn (pairAverage pairAverage_const_eq_sum pairPmf)
open scoped BigOperators

private def weightedMass (c d n i j : ℕ) : ℕ :=
  fastChoose n i * fastChoose (n - i) j * c ^ i * c ^ j * (d - 2 * c) ^ (n - i - j)

private def weightedMarginal (c d n i : ℕ) : ℕ :=
  fastChoose n i * c ^ i * (d - c) ^ (n - i)

def cappedWeightedPairMass (c d n : ℕ) : CappedPairMass :=
  cappedScalarMass (d ^ n) (weightedMarginal c d n) (weightedMass c d n)

private theorem pairPmf_eq_weightedMass (c d n i j : ℕ) (hd0 : 0 < d) (hd : 2 * c ≤ d) :
    pairPmf ((c : ℚ) / d) n i j = (weightedMass c d n i j : ℚ) / (d : ℚ) ^ n := by
  have hpos : (0 : ℚ) < d := by exact_mod_cast hd0
  by_cases hn : i + j ≤ n
  · have hm : 1 - 2 * ((c : ℚ) / d) = ((d : ℚ) - 2 * c) / d := by field_simp
    rw [pairPmf, hm, weightedMass, fastChoose_eq, fastChoose_eq]
    push_cast [Nat.cast_sub hd]
    rw [div_pow, div_pow, div_pow]
    simp only [div_eq_mul_inv, ← inv_pow]
    have he : ((d : ℚ)⁻¹) ^ (n - i - j) * ((d : ℚ)⁻¹) ^ i * ((d : ℚ)⁻¹) ^ j = ((d : ℚ)⁻¹) ^ n := by
      rw [← pow_add, ← pow_add, show n - i - j + i + j = n by omega]
    calc
      _ = ((n.choose i : ℚ) * ((n - i).choose j : ℚ) * (c : ℚ) ^ i * (c : ℚ) ^ j *
          ((d : ℚ) - 2 * c) ^ (n - i - j)) *
          (((d : ℚ)⁻¹) ^ (n - i - j) * ((d : ℚ)⁻¹) ^ i * ((d : ℚ)⁻¹) ^ j) := by ring
      _ = _ := by rw [he]
  · have hz : n.choose i = 0 ∨ (n - i).choose j = 0 := by
      by_cases hi : n < i
      · exact Or.inl (Nat.choose_eq_zero_of_lt hi)
      · exact Or.inr (Nat.choose_eq_zero_of_lt (by omega))
    rcases hz with h | h <;> simp [pairPmf, weightedMass, fastChoose_eq, h]

private theorem weightedMass_swap (c d n i j : ℕ) :
    weightedMass c d n i j = weightedMass c d n j i := by
  let D := d - 2 * c + 2
  have he (x y : ℕ) :
      weightedMass c d n x y = pairMassNum D n x y * c ^ x * c ^ y := by
    simp only [weightedMass, pairMassNum, D, Nat.add_sub_cancel]
    ac_rfl
  rw [he, he, pairMassNum_swap D n i j (by dsimp [D]; omega), Nat.mul_right_comm]

private theorem weightedMass_marginal (c d n i : ℕ) (hd : 2 * c ≤ d) :
    (∑ j ∈ Finset.range (n + 1), weightedMass c d n i j) = weightedMarginal c d n i := by
  have hsub : Finset.range (n - i + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  have hz : ∀ j ∈ Finset.range (n + 1), j ∉ Finset.range (n - i + 1) → weightedMass c d n i j = 0 := by
    intro j _ hj
    have hj' : n - i < j := by simpa [not_lt] using hj
    simp [weightedMass, fastChoose_eq, Nat.choose_eq_zero_of_lt hj']
  rw [← Finset.sum_subset hsub hz]
  unfold weightedMarginal
  have he := add_pow c (d - 2 * c) (n - i)
  rw [show c + (d - 2 * c) = d - c by omega] at he
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [weightedMass, fastChoose_eq]
  ac_rfl

private theorem weightedMass_total (c d n : ℕ) (hd : 2 * c ≤ d) :
    (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), weightedMass c d n i j) = d ^ n := by
  simp only [weightedMass_marginal c d n _ hd]
  have h := add_pow c (d - c) n
  rw [show c + (d - c) = d by omega] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [weightedMarginal, fastChoose_eq]
  ac_rfl

theorem iter_le_weightedJump (c d n : ℕ) (hd0 : 0 < d) (hd : 2 * c ≤ d) (hn : 7 ≤ n + 1)
    (V : PairValues) (a b : ℕ) :
    value2 (iter (addWeightedPair c d) n V) a b ≤
      value2 (pairFastJumpFromMass n (cappedWeightedPairMass c d n) V) a b := by
  let w (i j : ℕ) : ℤ := weightedMass c d n i j
  let m (i : ℕ) : ℤ := weightedMarginal c d n i
  have hwRow (i : ℕ) : ∑ j ∈ Finset.range (n + 1), w i j = m i := by
    unfold w m
    exact_mod_cast weightedMass_marginal c d n i hd
  have hwCol (j : ℕ) : ∑ i ∈ Finset.range (n + 1), w i j = m j := by
    have hs (i : ℕ) : w i j = w j i := congrArg Int.ofNat (weightedMass_swap c d n i j)
    simp only [hs, hwRow]
  have hwTotal : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), w i j = (d ^ n : ℕ) := by
    unfold w
    exact_mod_cast weightedMass_total c d n hd
  let x := min a 7
  let y := min b 7
  have hx : x < 8 := by dsimp [x]; omega
  have hy : y < 8 := by dsimp [y]; omega
  have hCoord (i j : ℕ) : value2 V (a + i) (b + j) = value2 V (x + i) (y + j) := by
    have ex : min (a + i) 7 = min (x + i) 7 := by dsimp [x]; omega
    have ey : min (b + j) 7 = min (y + j) 7 := by dsimp [y]; omega
    simp only [value2, ex, ey]
  let S := ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    weightedMass c d n i j * value2 V (x + i) (y + j)
  have hInt : cachedConvolutionInt (cappedWeightedPairMass c d n) V x y = S := by
    rw [cappedWeightedPairMass, cachedConvolutionInt_scalar,
      cappedScalarInt_eq n hn V x y w m _ hwRow hwCol hwTotal]
    simp only [S, w, Nat.cast_sum, Nat.cast_mul]
  have hAvg : pairAverage n (fun _ => (c : ℚ) / d) (fun i j => (value2 V (a + i) (b + j) : ℚ)) =
      (S : ℚ) / (d : ℚ) ^ n := by
    rw [pairAverage_const_eq_sum]
    simp_rw [pairPmf_eq_weightedMass c _ _ _ _ hd0 hd, hCoord, div_mul_eq_mul_div, ← Finset.sum_div]
    simp only [S, Nat.cast_sum, Nat.cast_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin (n + 1),
      (weightedMass c d n i j : ℚ) * value2 V (x + i) (y + j)) (n + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun j => (weightedMass c d n i j : ℚ) * value2 V (x + i) (y + j)) _
  have hr := iter_addWeightedPair_rounding c d n hd0 hd V a b
  rw [hAvg] at hr
  have hc := divCeil_spec S (d ^ n) (pow_pos hd0 _)
  rw [Nat.cast_pow] at hc
  have h := hr.trans (add_le_add hc (le_refl (n : ℚ)))
  have hR : value2 (pairFastJumpFromMass n (cappedWeightedPairMass c d n) V) a b = ceilDiv S (d ^ n) + n := by
    change ((Array.ofFn _)[x]?.getD #[])[y]?.getD 0 = _
    simp only [Array.getElem?_ofFn, hx, hy, ↓reduceDIte, Option.getD_some]
    change ceilDiv (cachedConvolutionInt (cappedWeightedPairMass c d n) V x y).toNat (d ^ n) + n = _
    rw [hInt, Int.toNat_natCast]
  rw [hR]
  exact_mod_cast h

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
