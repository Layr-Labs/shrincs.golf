import ShrincsGolfCandidate.RhoB2.PairOps
import ShrincsGolfCandidate.RhoB2.PairTree

/-!
# RHO-B2 · one-layer local target/prior counts (`Fin 32`, `Fin 6` digits) and free-visitor sums

Defines `LR C := Fin 32 × C`, `reqV`, `req`, `covAll`, `hitL`, `locf`, `locf2`, `locF`, `locJ`,
and proves the grouping/summation/free-visitor identities on `Fin 32` (`31` / `30`).
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

/-! ### Local leaf-requirement and cover predicates -/

abbrev LR (C : Type) := Fin 32 × C

def reqV (t y : Fin 32 × (Fin 6 → ℕ)) (i : Fin 6) : Prop :=
  if hi : i.val < 5 then
    divergesAt ⟨i.val, hi⟩ y.1 t.1 ∨ (sharesPrefix (i.val + 1) y.1 t.1 ∧ t.2 i ≤ y.2 i)
  else
    y.1 = t.1 ∧ t.2 i ≤ y.2 i

instance (t y : Fin 32 × (Fin 6 → ℕ)) (i : Fin 6) : Decidable (reqV t y i) := by
  unfold reqV; infer_instance

def req {C : Type} (dig : C → Fin 6 → ℕ) (t y : LR C) (i : Fin 6) : Prop :=
  reqV (t.1, dig t.2) (y.1, dig y.2) i

instance {C : Type} (dig : C → Fin 6 → ℕ) (t y : LR C) (i : Fin 6) : Decidable (req dig t y i) := by
  unfold req; infer_instance

def covAll {C : Type} (dig : C → Fin 6 → ℕ) {ι : Type*} (t : LR C) (p : ι → LR C) : Prop :=
  ∀ i : Fin 6, ∃ a : ι, req dig t (p a) i

instance {C : Type} (dig : C → Fin 6 → ℕ) {ι : Type*} [Fintype ι] (t : LR C) (p : ι → LR C) :
    Decidable (covAll dig t p) := by
  unfold covAll; infer_instance

def hitL {C : Type} {ι : Type*} [Fintype ι] (p : ι → LR C) (ℓ : Fin 32) : ℕ :=
  ∑ a : ι, if (p a).1 = ℓ then 1 else 0

theorem hitL_le {C : Type} {ι : Type*} [Fintype ι] (p : ι → LR C) (ℓ : Fin 32) :
    hitL p ℓ ≤ Fintype.card ι := by
  unfold hitL
  calc (∑ a : ι, if (p a).1 = ℓ then 1 else 0) ≤ ∑ _a : ι, 1 := by
        apply Finset.sum_le_sum; intro a _; split_ifs <;> omega
    _ = Fintype.card ι := by simp

theorem hitL_two_le {C : Type} {n : ℕ} (p : Fin n → LR C) (ℓ1 ℓ2 : Fin 32) (h : ℓ1 ≠ ℓ2) :
    hitL p ℓ1 + hitL p ℓ2 ≤ n := by
  unfold hitL
  rw [← Finset.sum_add_distrib]
  calc (∑ i, ((if (p i).1 = ℓ1 then 1 else 0) + if (p i).1 = ℓ2 then 1 else 0)) ≤ ∑ _i : Fin n, 1 := by
        apply Finset.sum_le_sum; intro i _
        by_cases h1 : (p i).1 = ℓ1
        · rw [if_pos h1, if_neg (fun h2 => h (h1.symm.trans h2))]
        · rw [if_neg h1]; split_ifs <;> omega
    _ = n := by simp

section Reindex

variable {C : Type}

theorem hitL_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') (p : ι' → LR C) (ℓ : Fin 32) :
    hitL (fun a => p (e a)) ℓ = hitL p ℓ := by
  unfold hitL; exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem covAll_reindex (dig : C → Fin 6 → ℕ) {ι ι' : Type*} (e : ι ≃ ι') (t : LR C) (p : ι' → LR C) :
    covAll dig t (fun a => p (e a)) ↔ covAll dig t p := by
  unfold covAll
  apply forall_congr'; intro i
  exact Equiv.exists_congr e (fun _ => Iff.rfl)

theorem sum_arrow_reindex {ι ι' A M : Type*} [Fintype ι] [Fintype ι'] [Fintype A]
    [DecidableEq ι] [DecidableEq ι'] [AddCommMonoid M] (e : ι ≃ ι') (f : (ι → A) → M) :
    ∑ p : ι' → A, f (fun a => p (e a)) = ∑ p : ι → A, f p :=
  Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl A)) _ _ (fun _ => rfl)

end Reindex

/-! ### Exact local counts (`locf`, `locf2`, `locJ`, `locF`) -/

section Local

variable {C : Type} [Fintype C] (dig : C → Fin 6 → ℕ)

def locf (n : ℕ) (ℓ : Fin 32) (v : ℕ) : ℕ :=
  ∑ y : C × (Fin n → LR C), if hitL y.2 ℓ = v ∧ covAll dig (ℓ, y.1) y.2 then 1 else 0

def locJ (n : ℕ) (ℓ1 ℓ2 : Fin 32) (v1 v2 : ℕ) : ℕ :=
  ∑ y : C × C × (Fin n → LR C),
    if hitL y.2.2 ℓ1 = v1 ∧ hitL y.2.2 ℓ2 = v2 ∧ covAll dig (ℓ1, y.1) y.2.2 ∧
        covAll dig (ℓ2, y.2.1) y.2.2 then 1 else 0

def locf2 (n : ℕ) (ℓ : Fin 32) (v : ℕ) : ℕ := locJ dig n ℓ ℓ v v

def locF (n : ℕ) (ℓ ℓ' : Fin 32) (v x : ℕ) : ℕ :=
  ∑ y : C × (Fin n → LR C), if hitL y.2 ℓ = v ∧ hitL y.2 ℓ' = x ∧ covAll dig (ℓ, y.1) y.2 then 1 else 0

theorem sum_group1 {α : Type*} [Fintype α] (n : ℕ) (φ : α → ℕ) (F : α → ℚ) (hφ : ∀ x, φ x ≤ n) :
    ∑ x : α, F x =
      ∑ v ∈ range (n + 1), ∑ x : α, (if φ x = v then F x else 0) := by
  have h : ∀ x : α, F x = ∑ v ∈ range (n + 1), if φ x = v then F x else 0 := by
    intro x
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hφ x)))]
  conv_lhs => arg 2; ext x; rw [h x]
  rw [Finset.sum_comm]

theorem sum_group2 {α : Type*} [Fintype α] (n : ℕ) (φ ψ : α → ℕ) (F : α → ℚ)
    (hφ : ∀ x, φ x ≤ n) (hψ : ∀ x, ψ x ≤ n) :
    ∑ x : α, F x =
      ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1), ∑ x : α,
        (if φ x = v ∧ ψ x = w then F x else 0) := by
  have h : ∀ x : α, F x =
      ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1), if φ x = v ∧ ψ x = w then F x else 0 := by
    intro x
    have e1 : ∀ v, (∑ w ∈ range (n + 1), if φ x = v ∧ ψ x = w then F x else 0) =
        if φ x = v then F x else 0 := by
      intro v
      by_cases hv : φ x = v
      · simp only [hv, true_and, if_true]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hψ x)))]
      · simp [hv]
    simp_rw [e1]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hφ x)))]
  conv_lhs => arg 2; ext x; rw [h x]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.sum_comm]

theorem locF_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ ℓ' : Fin 32) (G : ℕ → ℕ → ℚ) :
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
  rw [sum_group2 n _ _ _ hb hb']
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro x _
  unfold locF
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  by_cases h1' : hitL y.2 ℓ = v <;> by_cases h2' : hitL y.2 ℓ' = x <;>
    by_cases h3' : covAll dig (ℓ, y.1) y.2 <;> simp [h1', h2', h3']

theorem locf_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ : Fin 32) (G : ℕ → ℚ) :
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
  rw [sum_group1 n _ _ hb]
  apply Finset.sum_congr rfl; intro v _
  unfold locf
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  by_cases h1' : hitL y.2 ℓ = v <;> by_cases h3' : covAll dig (ℓ, y.1) y.2 <;> simp [h1', h3']

theorem locJ_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (hn : Fintype.card ι = n)
    (ℓ1 ℓ2 : Fin 32) (G : ℕ → ℕ → ℚ) :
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
  rw [sum_group2 n _ _ _ hb hb']
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro x _
  unfold locJ
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  by_cases h1' : hitL y.2.2 ℓ1 = v <;> by_cases h2' : hitL y.2.2 ℓ2 = x <;>
    by_cases h3' : covAll dig (ℓ1, y.1) y.2.2 <;> by_cases h4' : covAll dig (ℓ2, y.2.1) y.2.2 <;>
    simp [h1', h2', h3', h4']

end Local

/-! ### Cardinalities of leaf cells in `Fin 32 × C` and free-visitor sums -/

section Cards

variable {C : Type} [Fintype C]

theorem card_fst_eq (ℓ : Fin 32) : (univ.filter fun y : LR C => y.1 = ℓ).card = Fintype.card C := by
  have : (univ.filter fun y : LR C => y.1 = ℓ) = ({ℓ} : Finset (Fin 32)) ×ˢ (univ : Finset C) := by
    ext ⟨a, c⟩; simp [eq_comm]
  rw [this, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ]

theorem card_fst_ne (ℓ : Fin 32) :
    (univ.filter fun y : LR C => ¬ y.1 = ℓ).card = 31 * Fintype.card C := by
  have : (univ.filter fun y : LR C => ¬ y.1 = ℓ) = ((univ : Finset (Fin 32)).erase ℓ) ×ˢ (univ : Finset C) := by
    ext ⟨a, c⟩; simp
  rw [this, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_univ, Fintype.card_fin]

theorem card_fst_ne2 (ℓ1 ℓ2 : Fin 32) (h : ℓ1 ≠ ℓ2) :
    (univ.filter fun y : LR C => ¬ y.1 = ℓ1 ∧ ¬ y.1 = ℓ2).card = 30 * Fintype.card C := by
  have : (univ.filter fun y : LR C => ¬ y.1 = ℓ1 ∧ ¬ y.1 = ℓ2) =
      (((univ : Finset (Fin 32)).erase ℓ1).erase ℓ2) ×ˢ (univ : Finset C) := by
    ext ⟨a, c⟩; simp; tauto
  rw [this, Finset.card_product, Finset.card_erase_of_mem (by simp [Ne.symm h]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_fin]

theorem sum_free1 {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : Fin 32) (g : ℕ → ℚ) (c : ℕ) :
    ∑ p : ι → LR C, g (c + hitL p ℓ) =
      (Fintype.card C : ℚ) ^ Fintype.card ι * (op1 31)^[Fintype.card ι] g c := by
  unfold hitL
  rw [sum_hits1 (fun y : LR C => y.1 = ℓ) g c, card_fst_ne, card_fst_eq]
  have := opA_iter_scale (Fintype.card C : ℚ) 31 1 g (Fintype.card ι) c
  rw [mul_one] at this
  push_cast
  rw [show (31 : ℚ) * (Fintype.card C : ℚ) = (Fintype.card C : ℚ) * 31 by ring, this]

theorem sum_free2 {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ1 ℓ2 : Fin 32) (h : ℓ1 ≠ ℓ2)
    (g : ℕ → ℕ → ℚ) (c1 c2 : ℕ) :
    ∑ p : ι → LR C, g (c1 + hitL p ℓ1) (c2 + hitL p ℓ2) =
      (Fintype.card C : ℚ) ^ Fintype.card ι * (op2 30)^[Fintype.card ι] g c1 c2 := by
  unfold hitL
  rw [sum_hits2 (fun y : LR C => y.1 = ℓ1) (fun y : LR C => y.1 = ℓ2)
      (fun y h1 h2 => h (h1.symm.trans h2)) g c1 c2,
    card_fst_ne2 ℓ1 ℓ2 h, card_fst_eq, card_fst_eq]
  have := opB_iter_scale (Fintype.card C : ℚ) 30 1 1 g (Fintype.card ι) c1 c2
  rw [mul_one] at this
  push_cast
  rw [show (30 : ℚ) * (Fintype.card C : ℚ) = (Fintype.card C : ℚ) * 30 by ring, this]

end Cards

end ShrincsGolfCandidate.RhoB2
