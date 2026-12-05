import ShrincsGolfCandidate.RhoGlue.V5.LocalAverages
import Mathlib.Order.Interval.Finset.Nat

/-! The local coverage kernels restricted to feasible leaf hit counts. -/

namespace ShrincsGolfCandidate.RhoGlue.V5.D180

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.RhoB2.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables
open scoped BigOperators

private theorem positiveCounts_subset (n : ℕ) : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
  intro v hv
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hv).2)

theorem localSingleMean_le_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ : Fin 32) (G : ℕ → ℚ) (hG : ∀ v, 0 ≤ G v) (hnMax : n ≤ 10) :
    localSingleMean (ι := ι) ℓ G ≤
      ∑ v ∈ Finset.Icc 1 n, G v * ((v5LocalTables.single n v : ℚ) / v5LocalTables.scale) := by
  rw [localSingleMean_eq n hn]
  have he : (∑ v ∈ Finset.Icc 1 n, G v * localMass n 1 (locf digK n ℓ v)) =
      ∑ v ∈ Finset.range (n + 1), G v * localMass n 1 (locf digK n ℓ v) := by
    apply Finset.sum_subset (positiveCounts_subset n)
    intro v hv hmissing
    have hv' := Finset.mem_range.mp hv
    have hz : v = 0 := by
      simp only [Finset.mem_Icc] at hmissing
      omega
    simp [localMass, locf_eq_zero digK n ℓ v (Or.inl hz)]
  rw [← he]
  apply Finset.sum_le_sum
  intro v hv
  have h := Finset.mem_Icc.mp hv
  exact mul_le_mul_of_nonneg_left (single_mass_le n v ℓ hnMax h.1 h.2) (hG v)

theorem localCrossMean_le_support {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ ℓ' : Fin 32) (d : Fin 5) (hs : divergesAt d ℓ' ℓ)
    (G : ℕ → ℕ → ℚ) (hG : ∀ v x, 0 ≤ G v x) (hnMax : n ≤ 10) :
    localCrossMean (ι := ι) ℓ ℓ' G ≤
      ∑ v ∈ Finset.Icc 1 n, ∑ x ∈ Finset.range (n - v + 1),
        G v x * ((v5LocalTables.cross n v x : ℚ) / v5LocalTables.scale) := by
  rw [localCrossMean_eq n hn]
  have hne : ℓ ≠ ℓ' := by
    intro h
    subst ℓ'
    exact hs.2 rfl
  let F (v x : ℕ) := G v x * localMass n 1 (locF digK n ℓ ℓ' v x)
  have hZero : (∑ v ∈ Finset.Icc 1 n, ∑ x ∈ Finset.range (n + 1), F v x) =
      ∑ v ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1), F v x := by
    apply Finset.sum_subset (positiveCounts_subset n)
    intro v hv hmissing
    have hv' := Finset.mem_range.mp hv
    have hz : v = 0 := by
      simp only [Finset.mem_Icc] at hmissing
      omega
    apply Finset.sum_eq_zero
    intro x _
    simp only [F, localMass, locF_eq_zero digK n ℓ ℓ' v x hne (Or.inl hz), Nat.cast_zero, zero_div, mul_zero]
  change (∑ v ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1), F v x) ≤ _
  rw [← hZero]
  apply Finset.sum_le_sum
  intro v hv
  have h := Finset.mem_Icc.mp hv
  have he : (∑ x ∈ Finset.range (n - v + 1), F v x) = ∑ x ∈ Finset.range (n + 1), F v x := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro x _ hmissing
    have h' : n < v + x := by
      simp only [Finset.mem_range] at hmissing
      omega
    simp only [F, localMass, locF_eq_zero digK n ℓ ℓ' v x hne (Or.inr h'), Nat.cast_zero, zero_div, mul_zero]
  rw [← he]
  apply Finset.sum_le_sum
  intro x hx
  have hx' := Finset.mem_range.mp hx
  exact mul_le_mul_of_nonneg_left (cross_mass_le n v x ℓ ℓ' d hs hnMax h.1 (by omega)) (hG v x)

theorem localPairMean_shared_le_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ : Fin 32) (G : ℕ → ℚ) (hG : ∀ v, 0 ≤ G v) (hnMax : n ≤ 10) :
    localPairMean (ι := ι) ℓ ℓ (fun v _ => G v) ≤
      ∑ v ∈ Finset.Icc 1 n, G v * ((v5LocalTables.shared n v : ℚ) / v5LocalTables.scale) := by
  rw [localPairMean_eq n hn]
  have hDiag (v : ℕ) (hv : v ∈ Finset.range (n + 1)) :
      (∑ w ∈ Finset.range (n + 1), G v * localMass n 2 (locJ digK n ℓ ℓ v w)) =
        G v * localMass n 2 (locf2 digK n ℓ v) := by
    rw [Finset.sum_eq_single_of_mem v hv (fun w _ hw => ?_)]
    · rfl
    · have hZero : locJ digK n ℓ ℓ v w = 0 := by
        unfold locJ
        exact Finset.sum_eq_zero fun _ _ => if_neg (fun hy => hw (hy.2.1.symm.trans hy.1))
      simp [localMass, hZero]
  rw [show (∑ v ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (n + 1), G v * localMass n 2 (locJ digK n ℓ ℓ v w)) =
    ∑ v ∈ Finset.range (n + 1), G v * localMass n 2 (locf2 digK n ℓ v) from
      Finset.sum_congr rfl fun v hv => hDiag v hv]
  have he : (∑ v ∈ Finset.Icc 1 n, G v * localMass n 2 (locf2 digK n ℓ v)) =
      ∑ v ∈ Finset.range (n + 1), G v * localMass n 2 (locf2 digK n ℓ v) := by
    apply Finset.sum_subset (positiveCounts_subset n)
    intro v hv hmissing
    have hv' := Finset.mem_range.mp hv
    have hz : v = 0 := by
      simp only [Finset.mem_Icc] at hmissing
      omega
    simp [localMass, locf2_eq_zero digK n ℓ v (Or.inl hz)]
  rw [← he]
  apply Finset.sum_le_sum
  intro v hv
  have h := Finset.mem_Icc.mp hv
  exact mul_le_mul_of_nonneg_left (shared_mass_le n v ℓ hnMax h.1 h.2) (hG v)

theorem localPairMean_split_le_support {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (G : ℕ → ℕ → ℚ) (hG : ∀ v w, 0 ≤ G v w) (hnMax : n ≤ 10) :
    ((∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then 0 else localPairMean (ι := ι) ℓ ℓ' G) / (32 * 31)) ≤
      ∑ v ∈ Finset.Icc 1 n, ∑ w ∈ Finset.Icc 1 (n - v),
        G v w * ((v5LocalTables.split n v w : ℚ) / v5LocalTables.scale) := by
  let H (v w : ℕ) := if 1 ≤ v ∧ 1 ≤ w ∧ v + w ≤ n then G v w else 0
  have hH (v w : ℕ) : 0 ≤ H v w := by unfold H; split_ifs; exacts [hG _ _, le_rfl]
  have he (ℓ ℓ' : Fin 32) : (if ℓ = ℓ' then 0 else localPairMean (ι := ι) ℓ ℓ' G) =
      if ℓ = ℓ' then 0 else localPairMean (ι := ι) ℓ ℓ' H := by
    by_cases h : ℓ = ℓ'
    · simp only [h, ↓reduceIte]
    simp only [h, ↓reduceIte, localPairMean_eq n hn]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    by_cases hValid : 1 ≤ v ∧ 1 ≤ w ∧ v + w ≤ n
    · simp only [H, if_pos hValid]
    · have hZero : v = 0 ∨ w = 0 ∨ n < v + w := by omega
      simp only [localMass, locJ_eq_zero digK n ℓ ℓ' v w h hZero, Nat.cast_zero, zero_div, mul_zero]
  simp only [he]
  refine (localPairMean_split_le (ι := ι) n hn H hH hnMax).trans_eq ?_
  let F (v w : ℕ) := H v w * ((v5LocalTables.split n v w : ℚ) / v5LocalTables.scale)
  change (∑ v ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (n + 1), F v w) = _
  have hRestrict : (∑ v ∈ Finset.Icc 1 n, ∑ w ∈ Finset.range (n + 1), F v w) =
      ∑ v ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (n + 1), F v w := by
    apply Finset.sum_subset (positiveCounts_subset n)
    intro v hv hmissing
    have hv' := Finset.mem_range.mp hv
    have hz : v = 0 := by
      simp only [Finset.mem_Icc] at hmissing
      omega
    subst v
    apply Finset.sum_eq_zero
    intro w _
    have hMiss : ¬ (1 ≤ (0 : ℕ) ∧ 1 ≤ w ∧ 0 + w ≤ n) := by omega
    simp only [F, H, if_neg hMiss, zero_mul]
  rw [← hRestrict]
  apply Finset.sum_congr rfl
  intro v hv
  have h := Finset.mem_Icc.mp hv
  have hi : Finset.Icc 1 (n - v) ⊆ Finset.range (n + 1) := by
    intro w hw
    have hw' := (Finset.mem_Icc.mp hw).2
    exact Finset.mem_range.mpr (by omega)
  have heq : (∑ w ∈ Finset.Icc 1 (n - v), F v w) = ∑ w ∈ Finset.range (n + 1), F v w := by
    apply Finset.sum_subset hi
    intro w _ hw
    have hMiss : ¬ (1 ≤ v ∧ 1 ≤ w ∧ v + w ≤ n) := by
      simp only [Finset.mem_Icc] at hw
      omega
    simp only [F, H, hMiss, if_false, zero_mul]
  rw [← heq]
  apply Finset.sum_congr rfl
  intro w hw
  have hw' := Finset.mem_Icc.mp hw
  have hValid : 1 ≤ v ∧ 1 ≤ w ∧ v + w ≤ n := by omega
  simp only [F, H, if_pos hValid]

end ShrincsGolfCandidate.RhoGlue.V5.D180
