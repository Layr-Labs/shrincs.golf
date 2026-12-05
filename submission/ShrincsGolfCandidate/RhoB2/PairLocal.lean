import ShrincsGolfCandidate.RhoB2.PairModel

/-!
# RHO-B2 · local counts, the three-way prior split, and the free-visitor sum (`gen2`)

* `locf`, `locF`, `locJ`, `locf2`: exact local counts over `n` tree priors indexed by `Fin n`;
* `locf_sum`, `locF_sum`, `locJ_sum`: grouping any weighted sum over local configurations by hit counts
  (for any finite index type of the right size);
* `gen2`: summing over all priors, the priors outside the two inside sets act as free visitors and
  contribute `|C|^m · op1/op2` iterates (exact identity).
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

section Local

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

/-- Number of priors at leaf `ℓ`. -/
def hitL {ι : Type*} [Fintype ι] (p : ι → LR C) (ℓ : Fin 64) : ℕ :=
  ∑ i, if (p i).1 = ℓ then 1 else 0

/-- `f` count: one target at leaf `ℓ`, `n` tree priors, `v` of them at `ℓ`. -/
def locf (n : ℕ) (ℓ : Fin 64) (v : ℕ) : ℕ :=
  ∑ y : C × (Fin n → LR C), if hitL y.2 ℓ = v ∧ covAll dig (ℓ, y.1) y.2 then 1 else 0

/-- `F3` count: one target at leaf `ℓ`, `v` priors at `ℓ`, `x` priors at the other target's leaf `ℓ'`. -/
def locF (n : ℕ) (ℓ ℓ' : Fin 64) (v x : ℕ) : ℕ :=
  ∑ y : C × (Fin n → LR C), if hitL y.2 ℓ = v ∧ hitL y.2 ℓ' = x ∧ covAll dig (ℓ, y.1) y.2 then 1 else 0

/-- `J` count (same tree, targets at leaves `ℓ1`, `ℓ2`; `f2` when `ℓ1 = ℓ2`). -/
def locJ (n : ℕ) (ℓ1 ℓ2 : Fin 64) (v1 v2 : ℕ) : ℕ :=
  ∑ y : C × C × (Fin n → LR C),
    if hitL y.2.2 ℓ1 = v1 ∧ hitL y.2.2 ℓ2 = v2 ∧ covAll dig (ℓ1, y.1) y.2.2 ∧ covAll dig (ℓ2, y.2.1) y.2.2
    then 1 else 0

/-- `f2` count: both targets at leaf `ℓ`. -/
def locf2 (n : ℕ) (ℓ : Fin 64) (v : ℕ) : ℕ := locJ dig n ℓ ℓ v v

theorem hitL_le {ι : Type*} [Fintype ι] (p : ι → LR C) (ℓ : Fin 64) : hitL p ℓ ≤ Fintype.card ι := by
  unfold hitL
  calc (∑ i, if (p i).1 = ℓ then 1 else 0) ≤ ∑ _i : ι, 1 :=
        Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = Fintype.card ι := by simp

theorem card_nextSet {q : ℕ} (p : Fin q → LR C) (ℓ : Fin 64) : (nextSet p ℓ).card = hitL p ℓ := by
  unfold nextSet hitL
  rw [Finset.card_filter]

/-! ### Reindexing the priors -/

theorem hitL_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (p : ι → LR C) (ℓ : Fin 64) :
    hitL (fun i' => p (e.symm i')) ℓ = hitL p ℓ := by
  unfold hitL
  exact (Fintype.sum_equiv e _ _ (fun i => by simp)).symm

theorem covAll_reindex {ι ι' : Type*} (e : ι ≃ ι') (t : LR C) (p : ι → LR C) :
    covAll dig t (fun i' => p (e.symm i')) ↔ covAll dig t p := by
  unfold covAll
  apply forall_congr'; intro i
  constructor
  · rintro ⟨a, ha⟩; exact ⟨e.symm a, ha⟩
  · rintro ⟨a, ha⟩; exact ⟨e a, by simpa using ha⟩

theorem sum_arrow_reindex {ι ι' M : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    [AddCommMonoid M] (e : ι ≃ ι') (K : (ι' → LR C) → M) :
    ∑ p : ι → LR C, K (fun i' => p (e.symm i')) = ∑ p' : ι' → LR C, K p' :=
  Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ (fun _ => rfl)

/-! ### Grouping weighted local sums by hit counts -/

theorem sum_group1 {X : Type*} [Fintype X] (n : ℕ) (φ : X → ℕ) (hφ : ∀ x, φ x ≤ n) (F : X → ℚ)
    (G : ℕ → ℚ) :
    ∑ x, F x * G (φ x) = ∑ v ∈ range (n + 1), G v * ∑ x, if φ x = v then F x else 0 := by
  have h : ∀ x, F x * G (φ x) = ∑ v ∈ range (n + 1), if φ x = v then G v * F x else 0 := by
    intro x
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hφ x)))]
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  split_ifs <;> simp

theorem sum_group2 {X : Type*} [Fintype X] (n : ℕ) (φ ψ : X → ℕ) (hφ : ∀ x, φ x ≤ n) (hψ : ∀ x, ψ x ≤ n)
    (F : X → ℚ) (G : ℕ → ℕ → ℚ) :
    ∑ x, F x * G (φ x) (ψ x) =
      ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1), G v w * ∑ x, if φ x = v ∧ ψ x = w then F x else 0 := by
  have h : ∀ x, F x * G (φ x) (ψ x) =
      ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1), if φ x = v ∧ ψ x = w then G v w * F x else 0 := by
    intro x
    have e1 : ∀ v, (∑ w ∈ range (n + 1), if φ x = v ∧ ψ x = w then G v w * F x else 0) =
        if φ x = v then G v (ψ x) * F x else 0 := by
      intro v
      by_cases hv : φ x = v
      · simp only [hv, true_and, if_true]
        rw [Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hψ x)))]
      · simp [hv]
    simp_rw [e1]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hφ x)))]
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  split_ifs <;> simp

/-- Group a weighted single-target local sum (any index type of size `n`) by `(hits ℓ, hits ℓ')`. -/
theorem locF_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ ℓ' : Fin 64) (G : ℕ → ℕ → ℚ) :
    (∑ y : C × (ι → LR C), if covAll dig (ℓ, y.1) y.2 then G (hitL y.2 ℓ) (hitL y.2 ℓ') else 0) =
      ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), G v x * (locF dig n ℓ ℓ' v x : ℚ) := by
  let e : ι ≃ Fin n := (Fintype.equivFin ι).trans (finCongr hn)
  have hre : (∑ y : C × (ι → LR C), if covAll dig (ℓ, y.1) y.2 then G (hitL y.2 ℓ) (hitL y.2 ℓ') else 0) =
      ∑ y : C × (Fin n → LR C), if covAll dig (ℓ, y.1) y.2 then G (hitL y.2 ℓ) (hitL y.2 ℓ') else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c _
    rw [← sum_arrow_reindex e (fun p' => if covAll dig (ℓ, c) p' then G (hitL p' ℓ) (hitL p' ℓ') else 0)]
    apply Finset.sum_congr rfl; intro p _
    simp only [hitL_reindex, covAll_reindex]
  rw [hre]
  have hb : ∀ y : C × (Fin n → LR C), hitL y.2 ℓ ≤ n := fun y => by simpa using hitL_le y.2 ℓ
  have hb' : ∀ y : C × (Fin n → LR C), hitL y.2 ℓ' ≤ n := fun y => by simpa using hitL_le y.2 ℓ'
  have h1 : ∀ y : C × (Fin n → LR C),
      (if covAll dig (ℓ, y.1) y.2 then G (hitL y.2 ℓ) (hitL y.2 ℓ') else 0) =
        (if covAll dig (ℓ, y.1) y.2 then (1 : ℚ) else 0) * G (hitL y.2 ℓ) (hitL y.2 ℓ') := by
    intro y; split_ifs <;> simp
  simp_rw [h1]
  rw [sum_group2 n _ _ hb hb']
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro x _
  congr 1
  unfold locF
  push_cast
  apply Finset.sum_congr rfl; intro y _
  by_cases h1 : hitL y.2 ℓ = v <;> by_cases h2 : hitL y.2 ℓ' = x <;>
    by_cases h3 : covAll dig (ℓ, y.1) y.2 <;> simp [h1, h2, h3]

/-- Single-cell version (`f`). -/
theorem locf_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ : Fin 64) (G : ℕ → ℚ) :
    (∑ y : C × (ι → LR C), if covAll dig (ℓ, y.1) y.2 then G (hitL y.2 ℓ) else 0) =
      ∑ v ∈ range (n + 1), G v * (locf dig n ℓ v : ℚ) := by
  let e : ι ≃ Fin n := (Fintype.equivFin ι).trans (finCongr hn)
  have hre : (∑ y : C × (ι → LR C), if covAll dig (ℓ, y.1) y.2 then G (hitL y.2 ℓ) else 0) =
      ∑ y : C × (Fin n → LR C), if covAll dig (ℓ, y.1) y.2 then G (hitL y.2 ℓ) else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c _
    rw [← sum_arrow_reindex e (fun p' => if covAll dig (ℓ, c) p' then G (hitL p' ℓ) else 0)]
    apply Finset.sum_congr rfl; intro p _
    simp only [hitL_reindex, covAll_reindex]
  rw [hre]
  have hb : ∀ y : C × (Fin n → LR C), hitL y.2 ℓ ≤ n := fun y => by simpa using hitL_le y.2 ℓ
  have h1 : ∀ y : C × (Fin n → LR C),
      (if covAll dig (ℓ, y.1) y.2 then G (hitL y.2 ℓ) else 0) =
        (if covAll dig (ℓ, y.1) y.2 then (1 : ℚ) else 0) * G (hitL y.2 ℓ) := by
    intro y; split_ifs <;> simp
  simp_rw [h1]
  rw [sum_group1 n _ hb]
  apply Finset.sum_congr rfl; intro v _
  congr 1
  unfold locf
  push_cast
  apply Finset.sum_congr rfl; intro y _
  by_cases h1 : hitL y.2 ℓ = v <;> by_cases h3 : covAll dig (ℓ, y.1) y.2 <;> simp [h1, h3]

/-- Same-tree pair version (`J`, and `f2` for `ℓ1 = ℓ2`). -/
theorem locJ_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ1 ℓ2 : Fin 64) (G : ℕ → ℕ → ℚ) :
    (∑ y : C × C × (ι → LR C), if covAll dig (ℓ1, y.1) y.2.2 ∧ covAll dig (ℓ2, y.2.1) y.2.2 then
        G (hitL y.2.2 ℓ1) (hitL y.2.2 ℓ2) else 0) =
      ∑ v ∈ range (n + 1), ∑ x ∈ range (n + 1), G v x * (locJ dig n ℓ1 ℓ2 v x : ℚ) := by
  let e : ι ≃ Fin n := (Fintype.equivFin ι).trans (finCongr hn)
  have hre : (∑ y : C × C × (ι → LR C), if covAll dig (ℓ1, y.1) y.2.2 ∧ covAll dig (ℓ2, y.2.1) y.2.2 then
        G (hitL y.2.2 ℓ1) (hitL y.2.2 ℓ2) else 0) =
      ∑ y : C × C × (Fin n → LR C), if covAll dig (ℓ1, y.1) y.2.2 ∧ covAll dig (ℓ2, y.2.1) y.2.2 then
        G (hitL y.2.2 ℓ1) (hitL y.2.2 ℓ2) else 0 := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro c1 _
    apply Finset.sum_congr rfl; intro c2 _
    rw [← sum_arrow_reindex e (fun p' => if covAll dig (ℓ1, c1) p' ∧ covAll dig (ℓ2, c2) p' then
        G (hitL p' ℓ1) (hitL p' ℓ2) else 0)]
    apply Finset.sum_congr rfl; intro p _
    simp only [hitL_reindex, covAll_reindex]
  rw [hre]
  have hb : ∀ y : C × C × (Fin n → LR C), hitL y.2.2 ℓ1 ≤ n := fun y => by simpa using hitL_le y.2.2 ℓ1
  have hb' : ∀ y : C × C × (Fin n → LR C), hitL y.2.2 ℓ2 ≤ n := fun y => by simpa using hitL_le y.2.2 ℓ2
  have h1 : ∀ y : C × C × (Fin n → LR C),
      (if covAll dig (ℓ1, y.1) y.2.2 ∧ covAll dig (ℓ2, y.2.1) y.2.2 then G (hitL y.2.2 ℓ1) (hitL y.2.2 ℓ2) else 0) =
        (if covAll dig (ℓ1, y.1) y.2.2 ∧ covAll dig (ℓ2, y.2.1) y.2.2 then (1 : ℚ) else 0) *
          G (hitL y.2.2 ℓ1) (hitL y.2.2 ℓ2) := by
    intro y; split_ifs <;> simp
  simp_rw [h1]
  rw [sum_group2 n _ _ hb hb']
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro x _
  congr 1
  unfold locJ
  push_cast
  apply Finset.sum_congr rfl; intro y _
  by_cases h1 : hitL y.2.2 ℓ1 = v <;> by_cases h2 : hitL y.2.2 ℓ2 = x <;>
    by_cases h3 : covAll dig (ℓ1, y.1) y.2.2 <;> by_cases h4 : covAll dig (ℓ2, y.2.1) y.2.2 <;>
    simp [h1, h2, h3, h4]

end Local

/-! ### Cardinalities of leaf cells in `Fin 64 × C` -/

section Cards

variable {C : Type} [Fintype C] [DecidableEq C]

theorem card_fst_eq (ℓ : Fin 64) : (univ.filter fun y : LR C => y.1 = ℓ).card = Fintype.card C := by
  have : (univ.filter fun y : LR C => y.1 = ℓ) = ({ℓ} : Finset (Fin 64)) ×ˢ (univ : Finset C) := by
    ext ⟨a, c⟩; simp [eq_comm]
  rw [this, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]

theorem card_fst_ne (ℓ : Fin 64) :
    (univ.filter fun y : LR C => ¬ y.1 = ℓ).card = 63 * Fintype.card C := by
  have : (univ.filter fun y : LR C => ¬ y.1 = ℓ) = ((univ : Finset (Fin 64)).erase ℓ) ×ˢ (univ : Finset C) := by
    ext ⟨a, c⟩; simp
  rw [this, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_univ, Fintype.card_fin]

theorem card_fst_ne2 (ℓ1 ℓ2 : Fin 64) (h : ℓ1 ≠ ℓ2) :
    (univ.filter fun y : LR C => ¬ y.1 = ℓ1 ∧ ¬ y.1 = ℓ2).card = 62 * Fintype.card C := by
  have : (univ.filter fun y : LR C => ¬ y.1 = ℓ1 ∧ ¬ y.1 = ℓ2) =
      (((univ : Finset (Fin 64)).erase ℓ1).erase ℓ2) ×ˢ (univ : Finset C) := by
    ext ⟨a, c⟩; simp; tauto
  rw [this, Finset.card_product, Finset.card_erase_of_mem (by simp [Ne.symm h]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_fin]

/-- Free visitors, one tracked leaf. -/
theorem sum_free1 {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : Fin 64) (g : ℕ → ℚ) (c : ℕ) :
    ∑ p : ι → LR C, g (c + hitL p ℓ) =
      (Fintype.card C : ℚ) ^ Fintype.card ι * (op1 63)^[Fintype.card ι] g c := by
  unfold hitL
  rw [sum_hits1 (fun y : LR C => y.1 = ℓ) g c, card_fst_ne, card_fst_eq]
  have := opA_iter_scale (Fintype.card C : ℚ) 63 1 g (Fintype.card ι) c
  rw [mul_one] at this
  push_cast
  rw [show (63 : ℚ) * (Fintype.card C : ℚ) = (Fintype.card C : ℚ) * 63 by ring, this]
  rfl

/-- Free visitors, two tracked leaves. -/
theorem sum_free2 {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ1 ℓ2 : Fin 64) (h : ℓ1 ≠ ℓ2)
    (g : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    ∑ p : ι → LR C, g (c1 + hitL p ℓ1) (c2 + hitL p ℓ2) =
      (Fintype.card C : ℚ) ^ Fintype.card ι * (op2 62)^[Fintype.card ι] g c1 c2 := by
  unfold hitL
  rw [sum_hits2 (fun y : LR C => y.1 = ℓ1) (fun y : LR C => y.1 = ℓ2)
      (fun y h1 h2 => h (h1.symm.trans h2)) g c1 c2,
    card_fst_ne2 ℓ1 ℓ2 h, card_fst_eq, card_fst_eq]
  have := opB_iter_scale (Fintype.card C : ℚ) 62 1 1 g (Fintype.card ι) c1 c2
  rw [mul_one] at this
  push_cast
  rw [show (62 : ℚ) * (Fintype.card C : ℚ) = (Fintype.card C : ℚ) * 62 by ring, this]
  rfl

end Cards

end ShrincsGolfCandidate.RhoB2
