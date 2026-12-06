import ShrincsGolfCandidate.RhoGlue.V5.Weights

/-! Weighted local expectations grouped by the two leaf hit counts. -/

namespace ShrincsGolfCandidate.RhoGlue.V5.D180

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.RhoB2.V5
open ShrincsGolfCandidate.Fable.T1.BgsRhoTables
open scoped BigOperators

noncomputable def localSingleMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ : Fin 32) (G : ℕ → ℚ) : ℚ :=
  (∑ y : KC × (ι → LR KC), if covAll digK (ℓ, y.1) y.2 then G (hitL y.2 ℓ) else 0) /
    ((32 : ℚ) ^ Fintype.card ι * (BGS_NK : ℚ) ^ (Fintype.card ι + 1))

noncomputable def localCrossMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) : ℚ :=
  (∑ y : KC × (ι → LR KC), if covAll digK (ℓ, y.1) y.2 then G (hitL y.2 ℓ) (hitL y.2 ℓ') else 0) /
    ((32 : ℚ) ^ Fintype.card ι * (BGS_NK : ℚ) ^ (Fintype.card ι + 1))

theorem localSingleMean_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ : Fin 32) (G : ℕ → ℚ) :
    localSingleMean (ι := ι) ℓ G = ∑ v ∈ Finset.range (n + 1), G v * localMass n 1 (locf digK n ℓ v) := by
  rw [localSingleMean, locf_sum digK n hn ℓ G, hn]
  simp only [localMass, Finset.sum_div, mul_div_assoc]

theorem localCrossMean_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) :
    localCrossMean (ι := ι) ℓ ℓ' G =
      ∑ v ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1), G v x * localMass n 1 (locF digK n ℓ ℓ' v x) := by
  rw [localCrossMean, locF_sum digK n hn ℓ ℓ' G, hn]
  simp only [localMass, Finset.sum_div, mul_div_assoc]

/-- Average the continuation after coverage at one owner and a single target leaf hit count. -/
theorem localSingleMean_le {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ : Fin 32) (G : ℕ → ℚ) (hG : ∀ v, 0 ≤ G v) (hnMax : n ≤ 10) :
    localSingleMean (ι := ι) ℓ G ≤
      ∑ v ∈ Finset.range (n + 1), G v * ((v5LocalTables.single n v : ℚ) / v5LocalTables.scale) := by
  rw [localSingleMean_eq n hn]
  apply Finset.sum_le_sum
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (hG v)
  by_cases hv0 : v = 0
  · rw [locf_eq_zero digK n ℓ v (Or.inl hv0)]
    simp only [localMass, Nat.cast_zero, zero_div]
    positivity
  · exact single_mass_le n v ℓ hnMax (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hv))

/-- Bound continuation weights for hits to either leaf when only the first
    target at this owner requires local coverage. -/
theorem localCrossMean_le {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ ℓ' : Fin 32) (d : Fin 5) (hs : divergesAt d ℓ' ℓ)
    (G : ℕ → ℕ → ℚ) (hG : ∀ v x, 0 ≤ G v x) (hnMax : n ≤ 10) :
    localCrossMean (ι := ι) ℓ ℓ' G ≤
      ∑ v ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1),
        G v x * ((v5LocalTables.cross n v x : ℚ) / v5LocalTables.scale) := by
  rw [localCrossMean_eq n hn]
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hG v x)
  by_cases h : 1 ≤ v ∧ v + x ≤ n
  · exact cross_mass_le n v x ℓ ℓ' d hs hnMax h.1 h.2
  · have hne : ℓ ≠ ℓ' := by
      intro he
      subst ℓ'
      exact hs.2 rfl
    rw [locF_eq_zero digK n ℓ ℓ' v x hne (by omega)]
    simp only [localMass, Nat.cast_zero, zero_div]
    positivity

noncomputable def localPairMean {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) : ℚ :=
  (∑ y : KC × KC × (ι → LR KC), if covAll digK (ℓ, y.1) y.2.2 ∧ covAll digK (ℓ', y.2.1) y.2.2 then
    G (hitL y.2.2 ℓ) (hitL y.2.2 ℓ') else 0) /
    ((32 : ℚ) ^ Fintype.card ι * (BGS_NK : ℚ) ^ (Fintype.card ι + 2))

theorem localPairMean_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) :
    localPairMean (ι := ι) ℓ ℓ' G =
      ∑ v ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (n + 1), G v w * localMass n 2 (locJ digK n ℓ ℓ' v w) := by
  rw [localPairMean, locJ_sum digK n hn ℓ ℓ' G, hn]
  simp only [localMass, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  ring

private theorem locJ_same_zero (n v w : ℕ) (ℓ : Fin 32) (h : v ≠ w) :
    locJ digK n ℓ ℓ v w = 0 := by
  unfold locJ
  exact Finset.sum_eq_zero fun _ _ => if_neg (fun hy => h (hy.1.symm.trans hy.2.1))

/-- For a common target leaf, only the shared kernel is needed. -/
theorem localPairMean_shared_le {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ : Fin 32) (G : ℕ → ℚ) (hG : ∀ v, 0 ≤ G v) (hnMax : n ≤ 10) :
    localPairMean (ι := ι) ℓ ℓ (fun v _ => G v) ≤
      ∑ v ∈ Finset.range (n + 1), G v * ((v5LocalTables.shared n v : ℚ) / v5LocalTables.scale) := by
  rw [localPairMean_eq n hn]
  apply Finset.sum_le_sum
  intro v hv
  rw [Finset.sum_eq_single_of_mem v hv (fun w _ hw => by simp [localMass, locJ_same_zero n v w ℓ (Ne.symm hw)])]
  change G v * localMass n 2 (locf2 digK n ℓ v) ≤ _
  by_cases hv0 : v = 0
  · subst v
    rw [locf2_eq_zero digK n ℓ 0 (Or.inl rfl)]
    simp only [localMass, Nat.cast_zero, zero_div, mul_zero]
    exact mul_nonneg (hG 0) (by positivity)
  · exact mul_le_mul_of_nonneg_left (shared_mass_le n v ℓ hnMax (by omega)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hv))) (hG v)

theorem split_mass_le_all (n v w : ℕ) (hn : n ≤ 10) :
    ((∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then 0 else
      localMass n 2 (locJ digK n ℓ ℓ' v w)) / (32 * 31)) ≤
      (v5LocalTables.split n v w : ℚ) / v5LocalTables.scale := by
  by_cases h : 1 ≤ v ∧ 1 ≤ w ∧ v + w ≤ n
  · exact split_mass_le n v w hn h.1 h.2.1 h.2.2
  · have hzero : v = 0 ∨ w = 0 ∨ n < v + w := by omega
    have he (ℓ ℓ' : Fin 32) : (if ℓ = ℓ' then 0 else localMass n 2 (locJ digK n ℓ ℓ' v w)) = 0 := by
      by_cases hℓ : ℓ = ℓ'
      · rw [if_pos hℓ]
      · simp [hℓ, localMass, locJ_eq_zero digK n ℓ ℓ' v w hℓ hzero]
    simp only [he, Finset.sum_const_zero, zero_div]
    positivity

/-- The split kernel bounds the weighted coverage expectation when the
    two target leaves in the common owner are distinct. -/
theorem localPairMean_split_le {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (G : ℕ → ℕ → ℚ) (hG : ∀ v w, 0 ≤ G v w) (hnMax : n ≤ 10) :
    ((∑ ℓ : Fin 32, ∑ ℓ' : Fin 32, if ℓ = ℓ' then 0 else localPairMean (ι := ι) ℓ ℓ' G) / (32 * 31)) ≤
      ∑ v ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (n + 1),
        G v w * ((v5LocalTables.split n v w : ℚ) / v5LocalTables.scale) := by
  let S := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  let H (leaves : Fin 32 × Fin 32) (counts : ℕ × ℕ) :=
    if leaves.1 = leaves.2 then 0 else localMass n 2 (locJ digK n leaves.1 leaves.2 counts.1 counts.2)
  have hLocal (ℓ ℓ' : Fin 32) :
      (if ℓ = ℓ' then 0 else localPairMean (ι := ι) ℓ ℓ' G) =
        ∑ p ∈ S, G p.1 p.2 * H (ℓ, ℓ') p := by
    by_cases h : ℓ = ℓ'
    · simp [H, h]
    · rw [if_neg h, localPairMean_eq n hn]
      simp only [S, Finset.sum_product, H, h, ↓reduceIte]
  calc
    _ = (∑ leaves : Fin 32 × Fin 32, ∑ counts ∈ S, G counts.1 counts.2 * H leaves counts) / (32 * 31) := by
      simp only [Fintype.sum_prod_type, hLocal]
    _ = ∑ counts ∈ S, G counts.1 counts.2 * ((∑ leaves : Fin 32 × Fin 32, H leaves counts) / (32 * 31)) := by
      rw [Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun counts _ => by rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ ∑ counts ∈ S, G counts.1 counts.2 * ((v5LocalTables.split n counts.1 counts.2 : ℚ) / v5LocalTables.scale) := by
      apply Finset.sum_le_sum
      intro counts _
      apply mul_le_mul_of_nonneg_left _ (hG counts.1 counts.2)
      simp only [H, Fintype.sum_prod_type]
      exact split_mass_le_all n counts.1 counts.2 hnMax
    _ = _ := by simp only [S, Finset.sum_product]

end ShrincsGolfCandidate.RhoGlue.V5.D180
