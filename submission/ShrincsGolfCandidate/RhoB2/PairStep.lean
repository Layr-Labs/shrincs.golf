import ShrincsGolfCandidate.RhoB2.PairLocal

/-!
# RHO-B2 · exact one-layer decomposition of the pair recursion

For a layer with trees holding `A1`, `A2` (shared tree `A1 = A2`, or disjoint), and any next-layer
weights `gs` (shared next tree) / `gt` (split next trees), the layer sum

  `∑_{t1, t2, priors} [t1 covered by A1][t2 covered by A2] · H(next state)`

is rewritten EXACTLY in terms of the local counts `locJ` (shared tree: `f2` when the two targets
share the leaf, `J` otherwise) and `locF` (two trees: products of `F3`, which is `f` when the
targets share the leaf), with all outsiders summed as free visitors (`op1 63`, `op2 62` iterates).
Saturated trees (coverage factor bounded by `1`) are handled by the one-sided versions.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

section Split

variable {q : ℕ}

/-- Priors outside both inside sets. -/
def outside (I1 I2 : Finset (Fin q)) : Finset (Fin q) := univ.filter fun a => a ∉ I1 ∧ a ∉ I2

theorem mem_outside {I1 I2 : Finset (Fin q)} {a : Fin q} : a ∈ outside I1 I2 ↔ a ∉ I1 ∧ a ∉ I2 := by
  simp [outside]

theorem card_outside (I1 I2 : Finset (Fin q)) (hd : Disjoint I1 I2) :
    (outside I1 I2).card + I1.card + I2.card = q := by
  have hu : I1 ∪ I2 ∪ outside I1 I2 = univ := by
    ext a; simp [outside]; tauto
  have hd2 : Disjoint (I1 ∪ I2) (outside I1 I2) := by
    rw [Finset.disjoint_left]; intro a ha hb
    rw [mem_outside] at hb
    rcases Finset.mem_union.mp ha with h | h
    · exact hb.1 h
    · exact hb.2 h
  have := Finset.card_union_of_disjoint hd2
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at this
  omega

theorem sum_split3 {M : Type*} [AddCommMonoid M] (I1 I2 : Finset (Fin q)) (hd : Disjoint I1 I2)
    (g : Fin q → M) :
    ∑ a, g a = ∑ a : {a // a ∈ I1}, g a.1 + ∑ a : {a // a ∈ I2}, g a.1 +
      ∑ a : {a // a ∈ outside I1 I2}, g a.1 := by
  rw [Finset.sum_coe_sort I1 g, Finset.sum_coe_sort I2 g, Finset.sum_coe_sort (outside I1 I2) g]
  have hd2 : Disjoint (I1 ∪ I2) (outside I1 I2) := by
    rw [Finset.disjoint_left]; intro a ha hb
    rw [mem_outside] at hb
    rcases Finset.mem_union.mp ha with h | h
    · exact hb.1 h
    · exact hb.2 h
  rw [← Finset.sum_union hd, ← Finset.sum_union hd2]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a; simp [outside]; tauto

/-- `(Fin q → X) ≃ (I1 → X) × (I2 → X) × (outside → X)`. -/
def split3 (I1 I2 : Finset (Fin q)) (hd : Disjoint I1 I2) (X : Type*) :
    (Fin q → X) ≃ ({a // a ∈ I1} → X) × ({a // a ∈ I2} → X) × ({a // a ∈ outside I1 I2} → X) where
  toFun p := (fun a => p a.1, fun a => p a.1, fun a => p a.1)
  invFun f a :=
    if h1 : a ∈ I1 then f.1 ⟨a, h1⟩
    else if h2 : a ∈ I2 then f.2.1 ⟨a, h2⟩
    else f.2.2 ⟨a, mem_outside.mpr ⟨h1, h2⟩⟩
  left_inv p := by
    funext a
    by_cases h1 : a ∈ I1
    · simp [h1]
    · by_cases h2 : a ∈ I2 <;> simp [h1, h2]
  right_inv f := by
    rcases f with ⟨f1, f2, f3⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a; simp [a.2]
    · funext a
      have : a.1 ∉ I1 := Finset.disjoint_right.mp hd a.2
      simp [this, a.2]
    · funext a
      have h := mem_outside.mp a.2
      simp [h.1, h.2]

end Split

section Gen

theorem sum_triple {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (F : α × β × γ → M) : ∑ x, F x = ∑ a, ∑ b, ∑ c, F (a, b, c) := by
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro a _; rw [Fintype.sum_prod_type]

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Next-layer weight as a function of the two target leaves and the two next-tree counts. -/
def Hf (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) (ℓ1 ℓ2 : Fin 64) (c1 c2 : ℕ) : ℚ :=
  if ℓ1 = ℓ2 then gs c1 else gt c1 c2

/-- Same, after summing `m` free visitors. -/
def Wf (m : ℕ) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) (ℓ1 ℓ2 : Fin 64) (c1 c2 : ℕ) : ℚ :=
  if ℓ1 = ℓ2 then (op1 63)^[m] gs c1 else (op2 62)^[m] gt c1 c2

theorem hitL_split3 {q : ℕ} (I1 I2 : Finset (Fin q)) (hd : Disjoint I1 I2) (p : Fin q → LR C)
    (ℓ : Fin 64) :
    hitL p ℓ = hitL (fun a : {a // a ∈ I1} => p a.1) ℓ + hitL (fun a : {a // a ∈ I2} => p a.1) ℓ +
      hitL (fun a : {a // a ∈ outside I1 I2} => p a.1) ℓ := by
  unfold hitL
  exact sum_split3 I1 I2 hd _

/-- **Free-visitor elimination.** Exact. -/
theorem gen2 {q : ℕ} (I1 I2 : Finset (Fin q)) (hd : Disjoint I1 I2)
    (Ψ : LR C → LR C → ({a // a ∈ I1} → LR C) → ({a // a ∈ I2} → LR C) → ℚ)
    (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) :
    ∑ x : LR C × LR C × (Fin q → LR C),
        Ψ x.1 x.2.1 (fun a => x.2.2 a.1) (fun a => x.2.2 a.1) *
          Hf gs gt x.1.1 x.2.1.1 (hitL x.2.2 x.1.1) (hitL x.2.2 x.2.1.1) =
      (Fintype.card C : ℚ) ^ (outside I1 I2).card *
        ∑ t1 : LR C, ∑ t2 : LR C, ∑ p1 : {a // a ∈ I1} → LR C, ∑ p2 : {a // a ∈ I2} → LR C,
          Ψ t1 t2 p1 p2 * Wf (outside I1 I2).card gs gt t1.1 t2.1
            (hitL p1 t1.1 + hitL p2 t1.1) (hitL p1 t2.1 + hitL p2 t2.1) := by
  rw [sum_triple]
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t1 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t2 _
  let K : ({a // a ∈ I1} → LR C) × ({a // a ∈ I2} → LR C) × ({a // a ∈ outside I1 I2} → LR C) → ℚ :=
    fun y => Ψ t1 t2 y.1 y.2.1 * Hf gs gt t1.1 t2.1
      (hitL y.1 t1.1 + hitL y.2.1 t1.1 + hitL y.2.2 t1.1) (hitL y.1 t2.1 + hitL y.2.1 t2.1 + hitL y.2.2 t2.1)
  rw [Fintype.sum_equiv (split3 I1 I2 hd (LR C)) _ K (fun p => by
    simp only [K, split3, Equiv.coe_fn_mk]
    rw [hitL_split3 I1 I2 hd p t1.1, hitL_split3 I1 I2 hd p t2.1])]
  rw [sum_triple]
  simp only [K]
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p1 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p2 _
  rw [← Finset.mul_sum]
  have hfree : ∑ pO : {a // a ∈ outside I1 I2} → LR C,
      Hf gs gt t1.1 t2.1 (hitL p1 t1.1 + hitL p2 t1.1 + hitL pO t1.1)
        (hitL p1 t2.1 + hitL p2 t2.1 + hitL pO t2.1) =
      (Fintype.card C : ℚ) ^ (outside I1 I2).card *
        Wf (outside I1 I2).card gs gt t1.1 t2.1 (hitL p1 t1.1 + hitL p2 t1.1) (hitL p1 t2.1 + hitL p2 t2.1) := by
    by_cases hℓ : t1.1 = t2.1
    · simp only [Hf, Wf, hℓ, if_true]
      rw [sum_free1 t2.1 gs, Fintype.card_coe]
    · simp only [Hf, Wf, hℓ, if_false]
      rw [sum_free2 t1.1 t2.1 hℓ gt, Fintype.card_coe]
  rw [hfree]
  try ring

/-! ### Empty inside sets -/

instance isEmpty_mem_empty {q : ℕ} : IsEmpty {a // a ∈ (∅ : Finset (Fin q))} :=
  ⟨fun a => absurd a.2 (Finset.notMem_empty a.1)⟩

theorem sum_empty_arrow {q : ℕ} {M : Type*} [AddCommMonoid M] (F : ({a // a ∈ (∅ : Finset (Fin q))} → LR C) → M) :
    ∑ p : {a // a ∈ (∅ : Finset (Fin q))} → LR C, F p = F isEmptyElim := by
  rw [Fintype.sum_unique]
  exact congrArg F (Subsingleton.elim _ _)

theorem hitL_empty {q : ℕ} (p : {a // a ∈ (∅ : Finset (Fin q))} → LR C) (ℓ : Fin 64) : hitL p ℓ = 0 := by
  unfold hitL; simp

theorem covIn_iff_covAll (dig : C → Fin 7 → ℕ) {q : ℕ} (t : LR C) (A : Finset (Fin q)) (p : Fin q → LR C) :
    covIn dig t A p ↔ covAll dig t (fun a : {a // a ∈ A} => p a.1) := by
  unfold covIn covAll
  apply forall_congr'; intro i
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩
  · rintro ⟨a, h⟩; exact ⟨a.1, a.2, h⟩

theorem covIn_empty (dig : C → Fin 7 → ℕ) {q : ℕ} (t : LR C) (p : Fin q → LR C) : ¬ covIn dig t ∅ p := by
  intro h; rcases h 0 with ⟨a, ha, _⟩; exact Finset.notMem_empty a ha

end Gen

/-! ### The layer sum and its exact case decompositions -/

section Cases

variable {C : Type} [Fintype C] [DecidableEq C] (dig : C → Fin 7 → ℕ)

/-- The layer sum with next-layer weights `Hf gs gt`. -/
def layerSum {q : ℕ} (A1 A2 : Finset (Fin q)) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) : ℚ :=
  ∑ x : LR C × LR C × (Fin q → LR C),
    if covIn dig x.1 A1 x.2.2 ∧ covIn dig x.2.1 A2 x.2.2 then
      Hf gs gt x.1.1 x.2.1.1 (hitL x.2.2 x.1.1) (hitL x.2.2 x.2.1.1)
    else 0

/-- Shared tree `A`: exact decomposition into `locJ` (= `f2` on the diagonal, `J` off it). -/
theorem layerSum_same {q : ℕ} (A : Finset (Fin q)) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ) :
    layerSum dig A A gs gt =
      (Fintype.card C : ℚ) ^ (q - A.card) *
        ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, ∑ v ∈ range (A.card + 1), ∑ x ∈ range (A.card + 1),
          Wf (q - A.card) gs gt ℓ1 ℓ2 v x * (locJ dig A.card ℓ1 ℓ2 v x : ℚ) := by
  have hd : Disjoint A (∅ : Finset (Fin q)) := Finset.disjoint_empty_right A
  have hm : (outside A ∅).card = q - A.card := by
    have := card_outside A ∅ hd; simp at this; omega
  unfold layerSum
  refine (Finset.sum_congr rfl (fun x _ => ?_)).trans ((gen2 A ∅ hd
    (fun t1 t2 p1 _ => if covAll dig t1 p1 ∧ covAll dig t2 p1 then (1 : ℚ) else 0) gs gt).trans ?_)
  · simp only [covIn_iff_covAll]
    split_ifs <;> simp
  rw [hm]
  congr 1
  simp_rw [sum_empty_arrow, hitL_empty, add_zero]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ℓ1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ℓ2 _
  rw [← locJ_sum dig (ι := {a // a ∈ A}) A.card (Fintype.card_coe A) ℓ1 ℓ2
    (fun v x => Wf (q - A.card) gs gt ℓ1 ℓ2 v x)]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e1 _
  apply Finset.sum_congr rfl; intro e2 _
  apply Finset.sum_congr rfl; intro p _
  split_ifs <;> simp

/-- The two-tree inner sum, grouped by `(v1, x1)` and `(v2, x2)`. -/
theorem two_inner {q : ℕ} (A1 A2 : Finset (Fin q)) (ℓ1 ℓ2 : Fin 64) (W : ℕ → ℕ → ℚ) :
    (∑ e1 : C, ∑ e2 : C, ∑ p1 : {a // a ∈ A1} → LR C, ∑ p2 : {a // a ∈ A2} → LR C,
      (if covAll dig (ℓ1, e1) p1 ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) *
        W (hitL p1 ℓ1 + hitL p2 ℓ1) (hitL p1 ℓ2 + hitL p2 ℓ2)) =
    ∑ v1 ∈ range (A1.card + 1), ∑ x1 ∈ range (A1.card + 1),
      ∑ v2 ∈ range (A2.card + 1), ∑ x2 ∈ range (A2.card + 1),
        W (v1 + x2) (x1 + v2) * ((locF dig A1.card ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig A2.card ℓ2 ℓ1 v2 x2 : ℚ)) := by
  let G : ℕ → ℕ → ℚ := fun a b => ∑ v2 ∈ range (A2.card + 1), ∑ x2 ∈ range (A2.card + 1),
    W (a + x2) (b + v2) * (locF dig A2.card ℓ2 ℓ1 v2 x2 : ℚ)
  have step1 : ∀ (e1 : C) (p1 : {a // a ∈ A1} → LR C),
      (∑ e2 : C, ∑ p2 : {a // a ∈ A2} → LR C,
        (if covAll dig (ℓ1, e1) p1 ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) *
          W (hitL p1 ℓ1 + hitL p2 ℓ1) (hitL p1 ℓ2 + hitL p2 ℓ2)) =
      if covAll dig (ℓ1, e1) p1 then G (hitL p1 ℓ1) (hitL p1 ℓ2) else 0 := by
    intro e1 p1
    by_cases hc : covAll dig (ℓ1, e1) p1
    · rw [if_pos hc]
      have h := locF_sum dig (ι := {a // a ∈ A2}) A2.card (Fintype.card_coe A2) ℓ2 ℓ1
        (fun a b => W (hitL p1 ℓ1 + b) (hitL p1 ℓ2 + a))
      simp only [G]
      rw [← h, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro e2 _
      apply Finset.sum_congr rfl; intro p2 _
      simp only [hc, true_and]
      split_ifs <;> simp
    · rw [if_neg hc]
      apply Finset.sum_eq_zero; intro e2 _
      apply Finset.sum_eq_zero; intro p2 _
      simp [hc]
  have h1 : (∑ e1 : C, ∑ e2 : C, ∑ p1 : {a // a ∈ A1} → LR C, ∑ p2 : {a // a ∈ A2} → LR C,
      (if covAll dig (ℓ1, e1) p1 ∧ covAll dig (ℓ2, e2) p2 then (1 : ℚ) else 0) *
        W (hitL p1 ℓ1 + hitL p2 ℓ1) (hitL p1 ℓ2 + hitL p2 ℓ2)) =
      ∑ y : C × ({a // a ∈ A1} → LR C), if covAll dig (ℓ1, y.1) y.2 then G (hitL y.2 ℓ1) (hitL y.2 ℓ2) else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro e1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p1 _
    exact step1 e1 p1
  rw [h1, locF_sum dig (ι := {a // a ∈ A1}) A1.card (Fintype.card_coe A1) ℓ1 ℓ2 G]
  apply Finset.sum_congr rfl; intro v1 _
  apply Finset.sum_congr rfl; intro x1 _
  simp only [G]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro v2 _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x2 _
  ring

/-- Two disjoint trees `A1`, `A2`: exact decomposition into products of `locF` (= `F3`). -/
theorem layerSum_two {q : ℕ} (A1 A2 : Finset (Fin q)) (hd : Disjoint A1 A2) (gs : ℕ → ℚ)
    (gt : ℕ → ℕ → ℚ) :
    layerSum dig A1 A2 gs gt =
      (Fintype.card C : ℚ) ^ (q - A1.card - A2.card) *
        ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64,
          ∑ v1 ∈ range (A1.card + 1), ∑ x1 ∈ range (A1.card + 1),
          ∑ v2 ∈ range (A2.card + 1), ∑ x2 ∈ range (A2.card + 1),
            Wf (q - A1.card - A2.card) gs gt ℓ1 ℓ2 (v1 + x2) (x1 + v2) *
              ((locF dig A1.card ℓ1 ℓ2 v1 x1 : ℚ) * (locF dig A2.card ℓ2 ℓ1 v2 x2 : ℚ)) := by
  have hm : (outside A1 A2).card = q - A1.card - A2.card := by
    have := card_outside A1 A2 hd; omega
  unfold layerSum
  refine (Finset.sum_congr rfl (fun x _ => ?_)).trans ((gen2 A1 A2 hd
    (fun t1 t2 p1 p2 => if covAll dig t1 p1 ∧ covAll dig t2 p2 then (1 : ℚ) else 0) gs gt).trans ?_)
  · simp only [covIn_iff_covAll]
    split_ifs <;> simp
  rw [hm]
  congr 1
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro ℓ1 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ℓ2 _
  exact two_inner dig A1 A2 ℓ1 ℓ2 (Wf (q - A1.card - A2.card) gs gt ℓ1 ℓ2)

/-- One tree saturated (its coverage bounded by `1`, its priors become free visitors): the tree of
target 2 holds `A2`. -/
theorem layerSum_le_sat1 {q : ℕ} (A1 A2 : Finset (Fin q)) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ)
    (hgs : ∀ c, 0 ≤ gs c) (hgt : ∀ c1 c2, 0 ≤ gt c1 c2) :
    layerSum dig A1 A2 gs gt ≤
      (Fintype.card C : ℚ) ^ (q - A2.card) * (Fintype.card C : ℚ) *
        ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, ∑ v2 ∈ range (A2.card + 1), ∑ x2 ∈ range (A2.card + 1),
          Wf (q - A2.card) gs gt ℓ1 ℓ2 x2 v2 * (locF dig A2.card ℓ2 ℓ1 v2 x2 : ℚ) := by
  have hd : Disjoint (∅ : Finset (Fin q)) A2 := Finset.disjoint_empty_left A2
  have hm : (outside ∅ A2).card = q - A2.card := by
    have := card_outside ∅ A2 hd; simp at this; omega
  have hHf : ∀ ℓ1 ℓ2 c1 c2, 0 ≤ Hf gs gt ℓ1 ℓ2 c1 c2 := by
    intro ℓ1 ℓ2 c1 c2; unfold Hf; split_ifs
    · exact hgs _
    · exact hgt _ _
  unfold layerSum
  calc (∑ x : LR C × LR C × (Fin q → LR C),
        if covIn dig x.1 A1 x.2.2 ∧ covIn dig x.2.1 A2 x.2.2 then
          Hf gs gt x.1.1 x.2.1.1 (hitL x.2.2 x.1.1) (hitL x.2.2 x.2.1.1) else 0)
      ≤ ∑ x : LR C × LR C × (Fin q → LR C),
          (fun (_t1 t2 : LR C) (_p1 : {a // a ∈ (∅ : Finset (Fin q))} → LR C) (p2 : {a // a ∈ A2} → LR C) =>
            if covAll dig t2 p2 then (1 : ℚ) else 0) x.1 x.2.1 (fun a => x.2.2 a.1) (fun a => x.2.2 a.1) *
            Hf gs gt x.1.1 x.2.1.1 (hitL x.2.2 x.1.1) (hitL x.2.2 x.2.1.1) := by
        apply Finset.sum_le_sum; intro x _
        simp only [covIn_iff_covAll]
        split_ifs with h1 h2
        · simp
        · exact absurd h1.2 h2
        · simpa using hHf _ _ _ _
        · simp
    _ = _ := by
        refine (gen2 ∅ A2 hd (fun _ t2 _ p2 => if covAll dig t2 p2 then (1 : ℚ) else 0) gs gt).trans ?_
        rw [hm]
        rw [mul_assoc]
        congr 1
        simp_rw [sum_empty_arrow, hitL_empty, zero_add]
        simp only [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ℓ1 _
        rw [Finset.sum_comm (s := (univ : Finset C)) (t := (univ : Finset (Fin 64)))]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ℓ2 _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        rw [← locF_sum dig (ι := {a // a ∈ A2}) A2.card (Fintype.card_coe A2) ℓ2 ℓ1
          (fun a b => Wf (q - A2.card) gs gt ℓ1 ℓ2 b a)]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro e2 _
        apply Finset.sum_congr rfl; intro p2 _
        split_ifs <;> simp

/-- Symmetric: tree of target 2 saturated, target 1's tree holds `A1`. -/
theorem layerSum_le_sat2 {q : ℕ} (A1 A2 : Finset (Fin q)) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ)
    (hgs : ∀ c, 0 ≤ gs c) (hgt : ∀ c1 c2, 0 ≤ gt c1 c2) :
    layerSum dig A1 A2 gs gt ≤
      (Fintype.card C : ℚ) ^ (q - A1.card) * (Fintype.card C : ℚ) *
        ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, ∑ v1 ∈ range (A1.card + 1), ∑ x1 ∈ range (A1.card + 1),
          Wf (q - A1.card) gs gt ℓ1 ℓ2 v1 x1 * (locF dig A1.card ℓ1 ℓ2 v1 x1 : ℚ) := by
  have hd : Disjoint A1 (∅ : Finset (Fin q)) := Finset.disjoint_empty_right A1
  have hm : (outside A1 ∅).card = q - A1.card := by
    have := card_outside A1 ∅ hd; simp at this; omega
  have hHf : ∀ ℓ1 ℓ2 c1 c2, 0 ≤ Hf gs gt ℓ1 ℓ2 c1 c2 := by
    intro ℓ1 ℓ2 c1 c2; unfold Hf; split_ifs
    · exact hgs _
    · exact hgt _ _
  unfold layerSum
  calc (∑ x : LR C × LR C × (Fin q → LR C),
        if covIn dig x.1 A1 x.2.2 ∧ covIn dig x.2.1 A2 x.2.2 then
          Hf gs gt x.1.1 x.2.1.1 (hitL x.2.2 x.1.1) (hitL x.2.2 x.2.1.1) else 0)
      ≤ ∑ x : LR C × LR C × (Fin q → LR C),
          (fun (t1 _t2 : LR C) (p1 : {a // a ∈ A1} → LR C) (_p2 : {a // a ∈ (∅ : Finset (Fin q))} → LR C) =>
            if covAll dig t1 p1 then (1 : ℚ) else 0) x.1 x.2.1 (fun a => x.2.2 a.1) (fun a => x.2.2 a.1) *
            Hf gs gt x.1.1 x.2.1.1 (hitL x.2.2 x.1.1) (hitL x.2.2 x.2.1.1) := by
        apply Finset.sum_le_sum; intro x _
        simp only [covIn_iff_covAll]
        split_ifs with h1 h2
        · simp
        · exact absurd h1.1 h2
        · simpa using hHf _ _ _ _
        · simp
    _ = _ := by
        refine (gen2 A1 ∅ hd (fun t1 _ p1 _ => if covAll dig t1 p1 then (1 : ℚ) else 0) gs gt).trans ?_
        rw [hm]
        rw [mul_assoc]
        congr 1
        simp_rw [sum_empty_arrow, hitL_empty, add_zero]
        simp only [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ℓ1 _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ℓ2 _
        rw [Finset.sum_comm]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        rw [← locF_sum dig (ι := {a // a ∈ A1}) A1.card (Fintype.card_coe A1) ℓ1 ℓ2
          (fun a b => Wf (q - A1.card) gs gt ℓ1 ℓ2 a b)]
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro e1 _
        apply Finset.sum_congr rfl; intro p1 _
        split_ifs <;> simp

/-- Both trees saturated (or the shared tree saturated): every coverage factor bounded by `1`. -/
theorem layerSum_le_sat {q : ℕ} (A1 A2 : Finset (Fin q)) (gs : ℕ → ℚ) (gt : ℕ → ℕ → ℚ)
    (hgs : ∀ c, 0 ≤ gs c) (hgt : ∀ c1 c2, 0 ≤ gt c1 c2) :
    layerSum dig A1 A2 gs gt ≤
      (Fintype.card C : ℚ) ^ q * (Fintype.card C : ℚ) ^ 2 *
        ∑ ℓ1 : Fin 64, ∑ ℓ2 : Fin 64, Wf q gs gt ℓ1 ℓ2 0 0 := by
  have hd : Disjoint (∅ : Finset (Fin q)) (∅ : Finset (Fin q)) := Finset.disjoint_empty_left _
  have hm : (outside (∅ : Finset (Fin q)) ∅).card = q := by
    have := card_outside (∅ : Finset (Fin q)) ∅ hd; simpa using this
  have hHf : ∀ ℓ1 ℓ2 c1 c2, 0 ≤ Hf gs gt ℓ1 ℓ2 c1 c2 := by
    intro ℓ1 ℓ2 c1 c2; unfold Hf; split_ifs
    · exact hgs _
    · exact hgt _ _
  unfold layerSum
  calc (∑ x : LR C × LR C × (Fin q → LR C),
        if covIn dig x.1 A1 x.2.2 ∧ covIn dig x.2.1 A2 x.2.2 then
          Hf gs gt x.1.1 x.2.1.1 (hitL x.2.2 x.1.1) (hitL x.2.2 x.2.1.1) else 0)
      ≤ ∑ x : LR C × LR C × (Fin q → LR C),
          (fun (_t1 _t2 : LR C) (_p1 : {a // a ∈ (∅ : Finset (Fin q))} → LR C)
            (_p2 : {a // a ∈ (∅ : Finset (Fin q))} → LR C) => (1 : ℚ)) x.1 x.2.1
              (fun a => x.2.2 a.1) (fun a => x.2.2 a.1) *
            Hf gs gt x.1.1 x.2.1.1 (hitL x.2.2 x.1.1) (hitL x.2.2 x.2.1.1) := by
        apply Finset.sum_le_sum; intro x _
        split_ifs
        · simp
        · simpa using hHf _ _ _ _
    _ = _ := by
        refine (gen2 ∅ ∅ hd (fun _ _ _ _ => (1 : ℚ)) gs gt).trans ?_
        rw [hm]
        rw [mul_assoc]
        congr 1
        simp_rw [sum_empty_arrow, hitL_empty, add_zero, one_mul]
        simp only [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ℓ1 _
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ℓ2 _
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Cases

end ShrincsGolfCandidate.RhoB2
