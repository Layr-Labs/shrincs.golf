import ShrincsGolfCandidate.M167_2832.FracCell
import Mathlib.Analysis.MeanInequalities

/-!
# Transition tables of one round from the exact cell formulas (`FracTable.lean`)

`Z` is the set of signatures with the target's last symbol, `M ⊆ Z` the ones with the target's owner.
`umean_cells` splits an average over positions by the sets of signatures at two leaves `l`, `l'`;
`cmean_cell14` is the exact value of one cell for one target; `cmean_holder` is Hölder's inequality inside a cell.
`k_table` and `A_table` are the tables `k` and `A` of `FracStep.step_diff`.
-/

namespace ShrincsGolfCandidate.M167_2832.FracTable

open Finset FracCell

/-- Uniform mean; over `ℚ` the same definition as `FracStep.umean`. -/
noncomputable def umean {𝕜 : Type*} [Field 𝕜] (A : Type*) [Fintype A] (f : A → 𝕜) : 𝕜 :=
  (∑ a, f a) / (Fintype.card A : 𝕜)

section Pairs
variable {Z : Type*} [DecidableEq Z]

/-- Disjoint pairs of subsets of `S`. -/
def pairs (S : Finset Z) : Finset (Finset Z × Finset Z) :=
  (S.powerset ×ˢ S.powerset).filter fun x => Disjoint x.1 x.2

theorem mem_pairs {S : Finset Z} {x : Finset Z × Finset Z} :
    x ∈ pairs S ↔ x.1 ⊆ S ∧ x.2 ⊆ S ∧ Disjoint x.1 x.2 := by
  simp [pairs, and_assoc]

/-- A disjoint pair in `M ∪ N` is a disjoint pair in `M` and one in `N`. Iterate for more parts. -/
theorem sum_pairs_union {β : Type*} [AddCommMonoid β] {M N : Finset Z} (h : Disjoint M N)
    (F : Finset Z → Finset Z → β) :
    ∑ x ∈ pairs (M ∪ N), F x.1 x.2 =
      ∑ a ∈ pairs M, ∑ b ∈ pairs N, F (a.1 ∪ b.1) (a.2 ∪ b.2) := by
  have key : ∀ {A B : Finset Z}, A ⊆ M → B ⊆ N → (A ∪ B) ∩ M = A ∧ (A ∪ B) ∩ N = B := by
    intro A B hA hB
    constructor
    · rw [union_inter_distrib_right, inter_eq_left.mpr hA,
        disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hB), union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr hB,
        disjoint_iff_inter_eq_empty.mp (h.mono_left hA), empty_union]
  have key2 : ∀ {A : Finset Z}, A ⊆ M ∪ N → A ∩ M ∪ A ∩ N = A := fun hA => by
    rw [← inter_union_distrib_left, inter_eq_left.mpr hA]
  rw [← sum_product']
  refine sum_nbij' (fun x => ((x.1 ∩ M, x.2 ∩ M), (x.1 ∩ N, x.2 ∩ N)))
    (fun y => (y.1.1 ∪ y.2.1, y.1.2 ∪ y.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨-, -, h3⟩ := mem_pairs.mp hx
    exact mem_product.mpr ⟨mem_pairs.mpr ⟨inter_subset_right, inter_subset_right,
      h3.mono inter_subset_left inter_subset_left⟩, mem_pairs.mpr ⟨inter_subset_right,
      inter_subset_right, h3.mono inter_subset_left inter_subset_left⟩⟩
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_product.mp hy
    obtain ⟨a1, a2, a3⟩ := mem_pairs.mp h1
    obtain ⟨b1, b2, b3⟩ := mem_pairs.mp h2
    refine mem_pairs.mpr ⟨union_subset_union a1 b1, union_subset_union a2 b2, ?_⟩
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨a3, h.mono a1 b2⟩,
      disjoint_union_right.mpr ⟨h.symm.mono b1 a2, b3⟩⟩
  · intro x hx
    obtain ⟨h1, h2, -⟩ := mem_pairs.mp hx
    exact Prod.ext (key2 h1) (key2 h2)
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_product.mp hy
    obtain ⟨a1, a2, -⟩ := mem_pairs.mp h1
    obtain ⟨b1, b2, -⟩ := mem_pairs.mp h2
    simp only [(key a1 b1).1, (key a1 b1).2, (key a2 b2).1, (key a2 b2).2]
  · intro x hx
    obtain ⟨h1, h2, -⟩ := mem_pairs.mp hx
    simp only [key2 h1, key2 h2]

variable {𝕜 : Type*} [Field 𝕜]

theorem sum_sub_card (S : Finset Z) {N : ℕ} (hN : S.card ≤ N) (φ : ℕ → 𝕜) :
    ∑ P ∈ S.powerset, φ P.card = ∑ v ∈ range (N + 1), (S.card.choose v : 𝕜) * φ v := by
  rw [sum_powerset_apply_card]
  simp only [nsmul_eq_mul]
  refine sum_subset (range_mono (by omega)) fun v _ hv => ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hv), Nat.cast_zero, zero_mul]

/-- Number of disjoint pairs with given sizes (terms outside the range are zero). -/
theorem sum_pairs_card (S : Finset Z) {N : ℕ} (hN : S.card ≤ N) (φ : ℕ → ℕ → 𝕜) :
    ∑ x ∈ pairs S, φ x.1.card x.2.card = ∑ v ∈ range (N + 1), ∑ b ∈ range (N + 1),
      (S.card.choose v : 𝕜) * ((S.card - v).choose b : 𝕜) * φ v b := by
  have h : ∑ x ∈ pairs S, φ x.1.card x.2.card =
      ∑ P ∈ S.powerset, ∑ Q ∈ (S \ P).powerset, φ P.card Q.card := by
    rw [sum_sigma']
    refine sum_nbij' (fun x => ⟨x.1, x.2⟩) (fun y => (y.1, y.2)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := mem_pairs.mp hx
      simp only [mem_sigma, mem_powerset]
      exact ⟨h1, subset_sdiff.mpr ⟨h2, h3.symm⟩⟩
    · intro y hy
      simp only [mem_sigma, mem_powerset, subset_sdiff] at hy
      exact mem_pairs.mpr ⟨hy.1, hy.2.1, hy.2.2.symm⟩
    all_goals intros; rfl
  have h2 := sum_sub_card S hN fun v => ∑ b ∈ range (N + 1), ((S.card - v).choose b : 𝕜) * φ v b
  simp_rw [mul_sum, ← mul_assoc] at h2
  rw [h, ← h2]
  refine sum_congr rfl fun P hP => ?_
  have hc := card_sdiff_of_subset (mem_powerset.mp hP)
  rw [sum_sub_card (S \ P) (N := N) (by omega) (φ P.card), hc]

end Pairs

/-! ### Cells -/

section Cells
variable {Z : Type*} [Fintype Z] [DecidableEq Z] {𝕜 : Type*} [Field 𝕜]

/-- Mean over the positions with exactly `P` at `l` and exactly `Q` at `l'`. -/
noncomputable def cmean (l l' : Fin 16) (P Q : Finset Z) (H : (Z → Fin 16) → 𝕜) : 𝕜 :=
  (∑ r ∈ pat l l' P Q, H r) / 14 ^ ((P ∪ Q)ᶜ).card

theorem mem_pat {l l' : Fin 16} {P Q : Finset Z} {r : Z → Fin 16} :
    r ∈ pat l l' P Q ↔ (univ.filter fun i => r i = l, univ.filter fun i => r i = l') = (P, Q) := by
  simp only [pat, mem_filter, mem_univ, true_and, Prod.mk.injEq, Finset.ext_iff, forall_and]

/-- The same cell seen from the other leaf. -/
theorem cmean_swap (l l' : Fin 16) (P Q : Finset Z) (H : (Z → Fin 16) → 𝕜) :
    cmean l l' P Q H = cmean l' l Q P H := by
  have : pat l l' P Q = pat l' l Q P := by
    ext r; simp only [pat, mem_filter, mem_univ, true_and, and_comm]
  rw [cmean, cmean, this, union_comm]

/-- All cells, no split by owner. -/
theorem umean_cells_univ [CharZero 𝕜] {l l' : Fin 16} (hl : l' ≠ l) (H : (Z → Fin 16) → 𝕜) (j k : ℕ) :
    umean (Z → Fin 16) (fun r => if (univ.filter fun i => r i = l).card = j ∧
        (univ.filter fun i => r i = l').card = k then H r else 0) =
      ∑ x ∈ pairs (univ : Finset Z), if x.1.card = j ∧ x.2.card = k then
        14 ^ (Fintype.card Z - j - k) / 16 ^ Fintype.card Z * cmean l l' x.1 x.2 H else 0 := by
  rw [umean, ← sum_fiberwise_of_maps_to (t := pairs (univ : Finset Z))
    (g := fun r : Z → Fin 16 => (univ.filter fun i => r i = l, univ.filter fun i => r i = l')), sum_div]
  · refine sum_congr rfl fun x hx => ?_
    have e : (univ.filter fun r : Z → Fin 16 =>
        (univ.filter fun i => r i = l, univ.filter fun i => r i = l') = x) = pat l l' x.1 x.2 := by
      ext r; rw [mem_pat]; simp
    have e2 : ∑ r ∈ pat l l' x.1 x.2, (if (univ.filter fun i => r i = l).card = j ∧
        (univ.filter fun i => r i = l').card = k then H r else 0) =
        ∑ r ∈ pat l l' x.1 x.2, (if x.1.card = j ∧ x.2.card = k then H r else 0) := by
      refine sum_congr rfl fun r hr => ?_
      have := mem_pat.mp hr
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2]
    rw [e, e2]
    split_ifs with h
    · obtain ⟨-, -, h3⟩ := mem_pairs.mp hx
      have hc : ((x.1 ∪ x.2)ᶜ).card = Fintype.card Z - j - k := by
        rw [card_compl, card_union_of_disjoint h3, h.1, h.2, Nat.sub_add_eq]
      rw [cmean, hc, Fintype.card_fun, Fintype.card_fin]
      have : (14 : 𝕜) ^ (Fintype.card Z - j - k) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      field_simp
    · simp
  · intro r _
    refine mem_pairs.mpr ⟨subset_univ _, subset_univ _, disjoint_left.mpr fun i h1 h2 => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hl (h2.symm.trans h1)

/-- **Decomposition into cells.** `V, B ⊆ M` and `V', B' ⊆ Mᶜ` are the signatures at `l` and `l'`; the others
are uniform on the other 14 leaves (`cmean`). A further split of `Mᶜ` is `sum_pairs_union`. -/
theorem umean_cells [CharZero 𝕜] (M : Finset Z) {l l' : Fin 16} (hl : l' ≠ l) (H : (Z → Fin 16) → 𝕜)
    (j k : ℕ) :
    umean (Z → Fin 16) (fun r => if (univ.filter fun i => r i = l).card = j ∧
        (univ.filter fun i => r i = l').card = k then H r else 0) =
      ∑ a ∈ pairs M, ∑ b ∈ pairs Mᶜ, if a.1.card + b.1.card = j ∧ a.2.card + b.2.card = k then
        14 ^ (Fintype.card Z - j - k) / 16 ^ Fintype.card Z *
          cmean l l' (a.1 ∪ b.1) (a.2 ∪ b.2) H else 0 := by
  rw [umean_cells_univ hl, ← union_compl M, sum_pairs_union disjoint_compl_right (fun P Q =>
    if P.card = j ∧ Q.card = k then
        14 ^ (Fintype.card Z - j - k) / 16 ^ Fintype.card Z * cmean l l' P Q H else 0)]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  obtain ⟨a1, a2, -⟩ := mem_pairs.mp ha
  obtain ⟨b1, b2, -⟩ := mem_pairs.mp hb
  rw [card_union_of_disjoint (disjoint_compl_right.mono a1 b1),
    card_union_of_disjoint (disjoint_compl_right.mono a2 b2)]

/-- Mean over the positions with exactly `P` at `l`. -/
noncomputable def cmean' (l : Fin 16) (P : Finset Z) (H : (Z → Fin 16) → 𝕜) : 𝕜 :=
  (∑ r ∈ pat' l P, H r) / 15 ^ (Pᶜ).card

/-- `umean_cells` for one leaf. -/
theorem umean_cells' [CharZero 𝕜] (M : Finset Z) (l : Fin 16) (H : (Z → Fin 16) → 𝕜) (j : ℕ) :
    umean (Z → Fin 16) (fun r => if (univ.filter fun i => r i = l).card = j then H r else 0) =
      ∑ V ∈ M.powerset, ∑ V' ∈ (Mᶜ).powerset, if V.card + V'.card = j then
        15 ^ (Fintype.card Z - j) / 16 ^ Fintype.card Z * cmean' l (V ∪ V') H else 0 := by
  rw [umean, ← sum_fiberwise_of_maps_to (t := M.powerset ×ˢ (Mᶜ).powerset)
    (g := fun r : Z → Fin 16 => (M.filter fun i => r i = l, (Mᶜ).filter fun i => r i = l)), sum_div,
    sum_product]
  · refine sum_congr rfl fun V hV => sum_congr rfl fun V' hV' => ?_
    rw [mem_powerset] at hV hV'
    have e : (univ.filter fun r : Z → Fin 16 =>
        (M.filter fun i => r i = l, (Mᶜ).filter fun i => r i = l) = (V, V')) = pat' l (V ∪ V') := by
      ext r
      simp only [pat', mem_filter, mem_univ, true_and, Prod.mk.injEq, Finset.ext_iff, mem_compl,
        mem_union, ← forall_and]
      refine forall_congr' fun i => ?_
      have h1 := @hV i
      have h2 := @hV' i
      rw [mem_compl] at h2
      tauto
    have e2 : ∑ r ∈ pat' l (V ∪ V'), (if (univ.filter fun i => r i = l).card = j then H r else 0) =
        ∑ r ∈ pat' l (V ∪ V'), (if V.card + V'.card = j then H r else 0) := by
      refine sum_congr rfl fun r hr => ?_
      have : (univ.filter fun i => r i = l) = V ∪ V' := by
        ext i
        simp only [pat', mem_filter, mem_univ, true_and] at hr ⊢
        exact hr i
      rw [this, card_union_of_disjoint (disjoint_compl_right.mono hV hV')]
    rw [e, e2]
    split_ifs with h
    · have hc : ((V ∪ V')ᶜ).card = Fintype.card Z - j := by
        rw [card_compl, card_union_of_disjoint (disjoint_compl_right.mono hV hV'), h]
      rw [cmean', hc, Fintype.card_fun, Fintype.card_fin]
      have : (15 : 𝕜) ^ (Fintype.card Z - j) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      field_simp
    · simp
  · intro r _
    simp

/-- Hölder's inequality inside a cell, jointly over positions `r` and a second uniform variable `w` (ranks). -/
theorem cmean_holder {A : Type*} [Fintype A] [Nonempty A] (l l' : Fin 16) (P Q : Finset Z)
    (f g : (Z → Fin 16) → A → ℝ) (hf : ∀ r w, 0 ≤ f r w) (hg : ∀ r w, 0 ≤ g r w) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    cmean l l' P Q (fun r => umean A fun w => f r w * g r w) ≤
      cmean l l' P Q (fun r => umean A fun w => f r w ^ p) ^ (1 / p) *
        cmean l l' P Q (fun r => umean A fun w => g r w ^ q) ^ (1 / q) := by
  have hD : (0 : ℝ) < Fintype.card A * 14 ^ ((P ∪ Q)ᶜ).card := by
    have : 0 < Fintype.card A := Fintype.card_pos
    positivity
  have e : ∀ F : (Z → Fin 16) → A → ℝ, cmean l l' P Q (fun r => umean A fun w => F r w) =
      (∑ x ∈ pat l l' P Q ×ˢ univ, F x.1 x.2) / (Fintype.card A * 14 ^ ((P ∪ Q)ᶜ).card) := by
    intro F
    rw [sum_product, ← div_div, sum_div]
    rfl
  rw [e, e, e, Real.div_rpow (sum_nonneg fun x _ => Real.rpow_nonneg (hf _ _) _) hD.le,
    Real.div_rpow (sum_nonneg fun x _ => Real.rpow_nonneg (hg _ _) _) hD.le, div_mul_div_comm,
    ← Real.rpow_add hD]
  have : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  rw [this, Real.rpow_one]
  exact div_le_div_of_nonneg_right
    (Real.inner_le_Lp_mul_Lq_of_nonneg _ hpq (fun x _ => hf _ _) fun x _ => hg _ _) hD.le

end Cells

/-! ### Foreign signatures -/

section Foreign

/-- Chance that `u` uniform draws from `n` leaves hit all of `s` given leaves. -/
def hitAll (n s u : ℕ) : ℚ :=
  ∑ k ∈ range (s + 1), (-1) ^ k * (s.choose k : ℚ) * (((n : ℚ) - k) / n) ^ u

/-- Chance that `u` foreign signatures on the 15 leaves `≠ l` cover no sibling block `d ∈ m`
(`miss15_eq`). The blocks have 8, 4, 2, 1 leaves. -/
def miss15 (m : Finset (Fin 4)) (u : ℕ) : ℚ :=
  ∑ S ∈ m.powerset, (-1) ^ S.card * hitAll 15 (∑ j ∈ S, 2 ^ (3 - j.val)) u

/-- The same on the 14 leaves `≠ l, l'`, with `l'` in block `d` and already hit iff `bu` (`miss14_eq`). -/
def miss14 (d : Fin 4) (m : Finset (Fin 4)) (bu : Bool) (u : ℕ) : ℚ :=
  ∑ S ∈ m.powerset, (-1) ^ S.card * if d ∈ S ∧ bu = false then 0 else
    hitAll 14 (∑ j ∈ S, (2 ^ (3 - j.val) - if j = d then 1 else 0)) u

/-- Union of the sibling blocks at the depths in `S`. -/
def blk (l : Fin 16) (S : Finset (Fin 4)) : Finset (Fin 16) :=
  univ.filter fun x => ∃ d ∈ S, inSibBlock d l x

theorem card_blk : ∀ l S, (blk l S).card = ∑ j ∈ S, 2 ^ (3 - j.val) := by decide +kernel

theorem card_blk' : ∀ d l l', inSibBlock d l l' → ∀ S,
    ((blk l S).erase l').card = ∑ j ∈ S, (2 ^ (3 - j.val) - if j = d then 1 else 0) := by
  decide +kernel

theorem mem_blk {d : Fin 4} {l l' : Fin 16} (h : inSibBlock d l l') (S : Finset (Fin 4)) :
    l' ∈ blk l S ↔ d ∈ S := by
  simp only [blk, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hs⟩
    exact (sib_iff d j l l' h).mp hs ▸ hj
  · exact fun hd => ⟨d, hd, h⟩

theorem self_notMem_blk (l : Fin 16) (S : Finset (Fin 4)) : l ∉ blk l S := by
  simp [blk, not_sib_self]

theorem ind_all {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (if ∀ x ∈ s, ¬ p x then (1 : ℚ) else 0) =
      ∑ S ∈ s.powerset, (-1) ^ S.card * if ∀ x ∈ S, p x then 1 else 0 := by
  classical
  have h1 : (if ∀ x ∈ s, ¬ p x then (1 : ℚ) else 0) = ∏ x ∈ s, (1 + -(if p x then 1 else 0)) := by
    rw [← prod_boole]
    exact prod_congr rfl fun x _ => by by_cases h : p x <;> simp [h]
  rw [h1, prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_neg, prod_boole]

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Depths whose whole sibling block is hit by signatures outside `M`. -/
def fgn (l : Fin 16) (r : Z → Fin 16) (M : Finset Z) : Finset (Fin 4) :=
  univ.filter fun d => ∀ x, inSibBlock d l x → ∃ i, i ∉ M ∧ r i = x

theorem ind_fgn (l : Fin 16) (r : Z → Fin 16) (M : Finset Z) (m : Finset (Fin 4)) :
    (if ∀ d ∈ m, d ∉ fgn l r M then (1 : ℚ) else 0) =
      ∑ S ∈ m.powerset, (-1) ^ S.card * ∑ K ∈ (blk l S).powerset, (-1) ^ K.card *
        ∏ i ∈ Mᶜ, if r i ∈ K then 0 else 1 := by
  refine Eq.trans (by congr) ((ind_all m fun d => d ∈ fgn l r M).trans ?_)
  refine sum_congr rfl fun S _ => ?_
  congr 1
  have h1 : (∀ d ∈ S, d ∈ fgn l r M) ↔ ∀ x ∈ blk l S, ¬ ∀ i, i ∉ M → r i ≠ x := by
    simp only [fgn, blk, mem_filter, mem_univ, true_and, not_forall, not_not, exists_prop]
    exact ⟨fun h x ⟨d, hd, hx⟩ => h d hd x hx, fun h d hd x hx => h x ⟨d, hd, hx⟩⟩
  refine Eq.trans ?_ ((ind_all (blk l S) fun x => ∀ i, i ∉ M → r i ≠ x).trans ?_)
  · by_cases h : ∀ d ∈ S, d ∈ fgn l r M
    · rw [if_pos h, if_pos (h1.mp h)]
    · rw [if_neg h, if_neg (mt h1.mpr h)]
  refine sum_congr rfl fun K _ => ?_
  congr 1
  have h2 : (∀ x ∈ K, ∀ i, i ∉ M → r i ≠ x) ↔ ∀ i ∈ Mᶜ, r i ∉ K := by
    simp only [mem_compl]
    exact ⟨fun h i hi hK => h _ hK i hi rfl, fun h x hx i hi e => h i hi (e ▸ hx)⟩
  by_cases h : ∀ x ∈ K, ∀ i, i ∉ M → r i ≠ x
  · rw [if_pos h, prod_eq_one fun i hi => if_neg (h2.mp h i hi)]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp (mt h2.mpr h)
    obtain ⟨hi, hK⟩ := Classical.not_imp.mp hi
    symm
    exact prod_eq_zero hi (if_pos (not_not.mp hK))

omit [Fintype Z] in
theorem prod_three' {S V B : Finset Z} (hV : V ⊆ S) (hB : B ⊆ S) (h : Disjoint V B) (a b o : ℚ) :
    ∏ i ∈ S, (if i ∈ V then a else if i ∈ B then b else o) =
      a ^ V.card * b ^ B.card * o ^ (S.card - V.card - B.card) := by
  have hc : (S \ (V ∪ B)).card = S.card - V.card - B.card := by
    rw [card_sdiff_of_subset (union_subset hV hB), card_union_of_disjoint h, Nat.sub_add_eq]
  rw [← prod_sdiff (union_subset hV hB), prod_union h, mul_comm, ← hc]
  congr 1
  · congr 1
    · exact prod_eq_pow_card fun i hi => if_pos hi
    · exact prod_eq_pow_card fun i hi => by rw [if_neg (disjoint_right.mp h hi), if_pos hi]
  · exact prod_eq_pow_card fun i hi => by
      simp only [mem_sdiff, mem_union, not_or] at hi
      rw [if_neg hi.2.1, if_neg hi.2.2]

theorem hit14 {d : Fin 4} {l l' : Fin 16} (h : inSibBlock d l l') (S : Finset (Fin 4)) (b u : ℕ) :
    ∑ K ∈ (blk l S).powerset, (-1 : ℚ) ^ K.card *
        ((if l' ∈ K then 0 else 1) ^ b * ((14 - ((K.erase l').card : ℚ)) / 14) ^ u) =
      if d ∈ S ∧ decide (0 < b) = false then 0 else
        hitAll 14 (∑ j ∈ S, (2 ^ (3 - j.val) - if j = d then 1 else 0)) u := by
  have key : ∑ K ∈ ((blk l S).erase l').powerset, (-1 : ℚ) ^ K.card *
      ((if l' ∈ K then 0 else 1) ^ b * ((14 - ((K.erase l').card : ℚ)) / 14) ^ u) =
      hitAll 14 (∑ j ∈ S, (2 ^ (3 - j.val) - if j = d then 1 else 0)) u := by
    rw [← card_blk' d l l' h S, hitAll,
      sum_congr rfl fun K hK => ?_, sum_sub_card _ le_rfl fun k => (-1 : ℚ) ^ k * ((14 - (k : ℚ)) / 14) ^ u]
    · refine sum_congr rfl fun k _ => ?_
      push_cast; ring
    · have : l' ∉ K := fun hl => notMem_erase l' _ (mem_powerset.mp hK hl)
      rw [if_neg this, one_pow, one_mul, erase_eq_of_notMem this]
  by_cases hd : d ∈ S
  · have hm := (mem_blk h S).mpr hd
    rw [← insert_erase hm, sum_powerset_insert (notMem_erase _ _), key]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp only [hd, lt_irrefl, decide_false, and_self, if_true]
      rw [← key, ← sum_add_distrib]
      refine sum_eq_zero fun K hK => ?_
      have : l' ∉ K := fun hl => notMem_erase l' _ (mem_powerset.mp hK hl)
      rw [card_insert_of_notMem this, erase_insert this, erase_eq_of_notMem this]
      ring
    · simp only [hb, decide_true, Bool.true_eq_false, and_false, if_false, add_eq_left]
      exact sum_eq_zero fun K _ => by simp [hb.ne']
  · rw [← key, erase_eq_of_notMem fun hm => hd ((mem_blk h S).mp hm)]
    simp [hd]

theorem ite_flip (K : Finset (Fin 16)) (x : Fin 16) :
    (if x ∈ K then (0 : ℚ) else 1) = 1 - if x ∈ K then 1 else 0 := by
  split_ifs <;> norm_num

theorem join_prod (M : Finset Z) (K : Finset (Fin 16)) (q : Fin 16 → ℚ) (r : Z → Fin 16) :
    (∏ i ∈ Mᶜ, if r i ∈ K then (0 : ℚ) else 1) * ∏ i ∈ M, q (r i) =
      ∏ i, if i ∈ M then q (r i) else if r i ∈ K then 0 else 1 := by
  rw [← prod_mul_prod_compl M, mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => (if_pos hi).symm
  · exact prod_congr rfl fun i hi => (if_neg (mem_compl.mp hi)).symm

theorem swap {ι κ ρ : Type*} (P : Finset ρ) (s : Finset ι) (t : ι → Finset κ) (e : ι → ℚ) (f : κ → ℚ)
    (X : ρ → κ → ℚ) (Y : ρ → ℚ) :
    ∑ r ∈ P, (∑ S ∈ s, e S * ∑ K ∈ t S, f K * X r K) * Y r =
      ∑ S ∈ s, e S * ∑ K ∈ t S, f K * ∑ r ∈ P, X r K * Y r := by
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun K _ => sum_congr rfl fun r _ => by ring

/-- One cell with two leaves: product weights `q` for `M`, no block `d ∈ m` covered by the others. -/
theorem core14 {d : Fin 4} {l l' : Fin 16} (h : inSibBlock d l l') (M : Finset Z)
    {a b : Finset Z × Finset Z} (ha : a ∈ pairs M) (hb : b ∈ pairs Mᶜ) (m : Finset (Fin 4))
    (q : Fin 16 → ℚ) :
    cmean l l' (a.1 ∪ b.1) (a.2 ∪ b.2)
        (fun r => (if ∀ d ∈ m, d ∉ fgn l r M then 1 else 0) * ∏ i ∈ M, q (r i)) =
      q l ^ a.1.card * q l' ^ a.2.card *
        ((∑ x ∈ univ.filter fun x => x ≠ l ∧ x ≠ l', q x) / 14) ^ (M.card - a.1.card - a.2.card) *
        miss14 d m (decide (0 < b.2.card)) ((Mᶜ).card - b.1.card - b.2.card) := by
  obtain ⟨a1, a2, a3⟩ := mem_pairs.mp ha
  obtain ⟨b1, b2, b3⟩ := mem_pairs.mp hb
  have hl : l' ≠ l := fun e => not_sib_self d l (e ▸ h)
  have hPQ : Disjoint (a.1 ∪ b.1) (a.2 ∪ b.2) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨a3, disjoint_compl_right.mono a1 b2⟩,
      disjoint_union_right.mpr ⟨(disjoint_compl_right.mono a2 b1).symm, b3⟩⟩
  have hc : (((a.1 ∪ b.1) ∪ (a.2 ∪ b.2))ᶜ).card =
      (M.card - a.1.card - a.2.card) + ((Mᶜ).card - b.1.card - b.2.card) := by
    have e1 := card_le_card (union_subset a1 a2)
    have e2 := card_le_card (union_subset b1 b2)
    rw [card_union_of_disjoint a3] at e1
    rw [card_union_of_disjoint b3] at e2
    have e3 := card_add_card_compl M
    rw [card_compl, card_union_of_disjoint hPQ, card_union_of_disjoint (disjoint_compl_right.mono a1 b1),
      card_union_of_disjoint (disjoint_compl_right.mono a2 b2)]
    omega
  have hK : ∀ S, ∀ K ∈ (blk l S).powerset,
      ∑ r ∈ pat l l' (a.1 ∪ b.1) (a.2 ∪ b.2), (∏ i ∈ Mᶜ, if r i ∈ K then (0 : ℚ) else 1) *
        ∏ i ∈ M, q (r i) =
      (q l ^ a.1.card * q l' ^ a.2.card *
        (∑ x ∈ univ.filter fun x => x ≠ l ∧ x ≠ l', q x) ^ (M.card - a.1.card - a.2.card)) *
      ((if l' ∈ K then 0 else 1) ^ b.2.card *
        (14 - ((K.erase l').card : ℚ)) ^ ((Mᶜ).card - b.1.card - b.2.card)) := by
    intro S K hKS
    have hlK : l ∉ K := fun hx => self_notMem_blk l S (mem_powerset.mp hKS hx)
    simp_rw [join_prod]
    rw [pat_eq hl hPQ, ← prod_univ_sum (f := fun i x => if i ∈ M then q x else if x ∈ K then 0 else 1),
      ← prod_mul_prod_compl M, ← prod_three' a1 a2 a3]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      have h1 : i ∉ b.1 := fun hx => mem_compl.mp (b1 hx) hi
      have h2 : i ∉ b.2 := fun hx => mem_compl.mp (b2 hx) hi
      simp only [mem_union, h1, h2, or_false, hi, if_true]
      split_ifs <;> simp
    · have e3 := prod_three' b1 b2 b3 1 (if l' ∈ K then (0 : ℚ) else 1) (14 - ((K.erase l').card : ℚ))
      rw [one_pow, one_mul] at e3
      rw [← e3]
      refine prod_congr rfl fun i hi => ?_
      rw [mem_compl] at hi
      have h1 : i ∉ a.1 := fun hx => hi (a1 hx)
      have h2 : i ∉ a.2 := fun hx => hi (a2 hx)
      simp only [mem_union, h1, h2, false_or, hi, if_false]
      split_ifs with h3 h4 h5
      · simp [hlK]
      · simp [h5]
      · simp [h5]
      · have e4 : (univ.filter fun x => x ≠ l ∧ x ≠ l').filter (fun x => x ∈ K) = K.erase l' := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_erase]
          exact ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨fun e => hlK (e ▸ hx.2), hx.1⟩, hx.2⟩⟩
        simp_rw [ite_flip]
        rw [sum_sub_distrib, sum_const, card_ne' l l' hl, sum_boole, e4]
        norm_num
  unfold cmean miss14
  simp_rw [ind_fgn]
  rw [hc, swap, mul_sum, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← hit14 h, sum_congr rfl fun K hKS => by rw [hK S K hKS], mul_sum, mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun K _ => ?_
  rw [div_pow, div_pow, pow_add]
  field_simp

theorem hit15 (l : Fin 16) (S : Finset (Fin 4)) (u : ℕ) :
    ∑ K ∈ (blk l S).powerset, (-1 : ℚ) ^ K.card * ((15 - (K.card : ℚ)) / 15) ^ u =
      hitAll 15 (∑ j ∈ S, 2 ^ (3 - j.val)) u := by
  rw [← card_blk l S, hitAll,
    sum_sub_card _ le_rfl fun k => (-1 : ℚ) ^ k * ((15 - (k : ℚ)) / 15) ^ u]
  refine sum_congr rfl fun k _ => ?_
  push_cast; ring

/-- `core14` for one leaf. -/
theorem core15 (l : Fin 16) (M : Finset Z) {V V' : Finset Z} (hV : V ⊆ M) (hV' : V' ⊆ Mᶜ)
    (m : Finset (Fin 4)) (q : Fin 16 → ℚ) :
    cmean' l (V ∪ V') (fun r => (if ∀ d ∈ m, d ∉ fgn l r M then 1 else 0) * ∏ i ∈ M, q (r i)) =
      q l ^ V.card * ((∑ x ∈ univ.filter fun x => x ≠ l, q x) / 15) ^ (M.card - V.card) *
        miss15 m ((Mᶜ).card - V'.card) := by
  have hc : ((V ∪ V')ᶜ).card = (M.card - V.card) + ((Mᶜ).card - V'.card) := by
    have e1 := card_le_card hV
    have e2 := card_le_card hV'
    have e3 := card_add_card_compl M
    rw [card_compl, card_union_of_disjoint (disjoint_compl_right.mono hV hV')]
    omega
  have hK : ∀ S, ∀ K ∈ (blk l S).powerset,
      ∑ r ∈ pat' l (V ∪ V'), (∏ i ∈ Mᶜ, if r i ∈ K then (0 : ℚ) else 1) * ∏ i ∈ M, q (r i) =
      (q l ^ V.card * (∑ x ∈ univ.filter fun x => x ≠ l, q x) ^ (M.card - V.card)) *
        (15 - (K.card : ℚ)) ^ ((Mᶜ).card - V'.card) := by
    intro S K hKS
    have hlK : l ∉ K := fun hx => self_notMem_blk l S (mem_powerset.mp hKS hx)
    simp_rw [join_prod]
    rw [pat'_eq, ← prod_univ_sum (f := fun i x => if i ∈ M then q x else if x ∈ K then 0 else 1),
      ← prod_mul_prod_compl M]
    have e2 := prod_three' hV (empty_subset M) (disjoint_empty_right V) (q l) 1
      (∑ x ∈ univ.filter fun x => x ≠ l, q x)
    have e3 := prod_three' hV' (empty_subset Mᶜ) (disjoint_empty_right V') 1 1 (15 - (K.card : ℚ))
    simp only [one_pow, one_mul, mul_one, card_empty, Nat.sub_zero, notMem_empty, if_false] at e2 e3
    rw [← e2, ← e3]
    congr 1
    · refine prod_congr rfl fun i hi => ?_
      have h1 : i ∉ V' := fun hx => mem_compl.mp (hV' hx) hi
      simp only [mem_union, h1, or_false, hi, if_true, notMem_empty, if_false]
      split_ifs <;> simp
    · refine prod_congr rfl fun i hi => ?_
      rw [mem_compl] at hi
      have h1 : i ∉ V := fun hx => hi (hV hx)
      simp only [mem_union, h1, false_or, hi, if_false, notMem_empty]
      split_ifs with h3
      · simp [hlK]
      · have e4 : (univ.filter fun x => x ≠ l).filter (fun x => x ∈ K) = K := by
          ext x
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun hx => hx.2, fun hx => ⟨fun e => hlK (e ▸ hx), hx⟩⟩
        simp_rw [ite_flip]
        rw [sum_sub_distrib, sum_const, card_ne l, sum_boole, e4]
        norm_num
  unfold cmean' miss15
  simp_rw [ind_fgn]
  rw [hc, swap, mul_sum, sum_div]
  refine sum_congr rfl fun S _ => ?_
  rw [← hit15 l, sum_congr rfl fun K hKS => by rw [hK S K hKS], mul_sum, mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun K _ => ?_
  rw [div_pow, div_pow, pow_add]
  field_simp

/-- `miss15` is the fraction it should be, for every leaf `l`. -/
theorem miss15_eq (U : Type*) [Fintype U] [DecidableEq U] (l : Fin 16) (m : Finset (Fin 4)) :
    ((univ.filter fun s : U → Fin 16 => (∀ i, s i ≠ l) ∧
        ∀ d ∈ m, ¬ ∀ x, inSibBlock d l x → ∃ i, s i = x).card : ℚ) / 15 ^ Fintype.card U =
      miss15 m (Fintype.card U) := by
  have h := core15 (Z := U) l ∅ (empty_subset _) (empty_subset _) m 1
  simp only [cmean', union_empty, compl_empty, card_univ, card_empty, Nat.sub_zero, pow_zero, prod_empty,
    mul_one, one_mul, sum_boole, filter_filter, pat', fgn, notMem_empty, iff_false, not_false_eq_true,
    true_and, mem_filter, mem_univ] at h
  exact h

/-- `miss14` is the fraction it should be, for all leaves `l`, `l'` with `l'` in block `d` of `l`. -/
theorem miss14_eq (U : Type*) [Fintype U] [DecidableEq U] {d : Fin 4} {l l' : Fin 16}
    (hd : inSibBlock d l l') (m : Finset (Fin 4)) (bu : Bool) :
    ((univ.filter fun s : U → Fin 16 => (∀ i, s i ≠ l ∧ s i ≠ l') ∧
        ∀ d ∈ m, ¬ ∀ x, inSibBlock d l x → (bu = true ∧ x = l') ∨ ∃ i, s i = x).card : ℚ) /
          14 ^ Fintype.card U = miss14 d m bu (Fintype.card U) := by
  have hl : l' ≠ l := fun e => not_sib_self d l (e ▸ hd)
  cases bu
  · have h := core14 (Z := U) hd ∅ (a := (∅, ∅)) (b := (∅, ∅)) (by simp [mem_pairs]) (by simp [mem_pairs]) m 1
    simp only [cmean, union_empty, compl_empty, card_univ, card_empty, Nat.sub_zero, pow_zero, prod_empty,
      mul_one, one_mul, sum_boole, filter_filter, pat, fgn, notMem_empty, iff_false, not_false_eq_true,
      true_and, mem_filter, mem_univ, lt_irrefl, decide_false] at h
    simpa using h
  · have h := core14 (Z := Option U) hd ∅ (a := (∅, ∅)) (b := (∅, {none})) (by simp [mem_pairs])
      (by simp [mem_pairs]) m 1
    simp only [cmean, union_empty, empty_union, compl_empty, card_univ, card_empty, Nat.sub_zero, pow_zero,
      prod_empty, mul_one, one_mul, sum_boole, filter_filter, pat, fgn, notMem_empty, iff_false,
      not_false_eq_true, true_and, mem_filter, mem_univ, card_singleton, zero_lt_one, decide_true,
      Fintype.card_option, Nat.add_sub_cancel, card_compl, mem_singleton] at h
    rw [← h]
    congr 2
    refine card_nbij' (fun s o => o.elim l' s) (fun r u => r (some u)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Option.forall, Option.exists,
        Option.elim] at hs ⊢
      refine ⟨⟨⟨hl, by simp⟩, fun u => ⟨(hs.1 u).1, by simpa using (hs.1 u).2⟩⟩, fun j hj hx => hs.2 j hj ?_⟩
      exact fun x h1 => (hx x h1).imp Eq.symm id
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Option.forall, Option.exists] at hr ⊢
      have h0 : r none = l' := by simpa using hr.1.1.2
      refine ⟨fun u => ⟨(hr.1.2 u).1, by simpa using (hr.1.2 u).2⟩, fun j hj hx => hr.2 j hj ?_⟩
      exact fun x h1 => (hx x h1).imp (fun e => h0.trans e.symm) id
    · intro s _; rfl
    · intro r hr
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Option.forall] at hr
      have h0 : r none = l' := by simpa using hr.1.1.2
      funext o
      cases o
      · exact h0.symm
      · rfl

end Foreign

/-! ### Tables -/

section Tables
variable {Z R : Type*} [Fintype Z] [DecidableEq Z] [Fintype R] {c : Fin 4 → ℕ} (word : R → Fin 4 → ℕ)

/-- Depths that a foreign block may not free if the join is to stay below `t`. -/
def act (t : G c) : Finset (Fin 4) := univ.filter fun d => (t d).val ≤ c d

/-- `v` own signatures at `l`, `o` own and `u` foreign ones on the other 15 leaves. -/
def cell15 (ν : G c → ℚ) (v o u : ℕ) : ℚ :=
  ∑ t, ν t * mass word t ^ v * ((∑ j : Fin 4, (2 : ℚ) ^ (3 - j.val) * pd word j t) / 15) ^ o *
    miss15 (act t) u

/-- `v` own signatures at `l`, `b` at `l'` in block `d`, `o` own and `u` foreign ones on the other 14 leaves;
`bu`: some foreign signature is at `l'`. -/
def cell14 (ν : G c → ℚ) (d : Fin 4) (v b o : ℕ) (bu : Bool) (u : ℕ) : ℚ :=
  ∑ t, ν t * mass word t ^ v * pd word d t ^ b *
    ((∑ j : Fin 4, ((2 : ℚ) ^ (3 - j.val) - if j = d then 1 else 0) * pd word j t) / 14) ^ o *
    miss14 d (act t) bu u

/-- Join of the own contributions and the foreign blocks. -/
def ownTot (c : Fin 4 → ℕ) (l : Fin 16) (M : Finset Z) (r : Z → Fin 16) (w : Z → R) : G c :=
  tot word c l (fun i : M => r i) (fun i : M => w i) (fgn l r M)

variable {word}

theorem fcon_le_iff (F : Finset (Fin 4)) (t : G c) : fcon c F ≤ t ↔ ∀ d ∈ act t, d ∉ F := by
  rw [Pi.le_def]
  refine forall_congr' fun d => ?_
  have := (t d).isLt
  simp only [act, mem_filter, mem_univ, true_and, fcon]
  split_ifs with h
  · simp only [Fin.le_def, Fin.val_last, h, not_true_eq_false, imp_false]; omega
  · simp [h]

theorem umean_restrict [Nonempty R] (M : Finset Z) (f : (M → R) → ℚ) :
    umean (Z → R) (fun w => f fun i => w i) = (∑ w, f w) / (Fintype.card R : ℚ) ^ Fintype.card M := by
  have hR : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e := (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ => R).sum_comp fun x => f x.1
  have e' : ∑ w : Z → R, f (fun i => w i) = ∑ x : ({i // i ∈ M} → R) × ({i // i ∉ M} → R), f x.1 := e
  have hc : Fintype.card Z = Fintype.card M + Fintype.card {i // i ∉ M} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have := card_le_univ M
    omega
  rw [umean, e', Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul]
  rw [← mul_sum, hc, pow_add]
  push_cast
  field_simp

/-- Ranks averaged out, positions fixed. -/
theorem umean_ownTot [Nonempty R] (g ν : G c → ℚ) (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0)
    (l : Fin 16) (M : Finset Z) (r : Z → Fin 16) :
    umean (Z → R) (fun w => g (ownTot word c l M r w)) = ∑ t, ν t *
      ((if ∀ d ∈ act t, d ∉ fgn l r M then 1 else 0) * ∏ i ∈ M, pr word l (r i) t) := by
  unfold ownTot
  rw [umean_restrict M fun w => g (tot word c l (fun i : M => r i) w (fgn l r M)), cell_eq g ν hν]
  refine sum_congr rfl fun t _ => ?_
  rw [if_congr (fcon_le_iff _ t) rfl rfl, mul_assoc, ← prod_coe_sort M fun i => pr word l (r i) t]

/-- **One cell, one target at `l`.** For a target at `l'` use `cmean_swap`. -/
theorem cmean_cell14 [Nonempty R] (hcap : ∀ x d, word x d ≤ c d) (g ν : G c → ℚ)
    (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0) {d : Fin 4} {l l' : Fin 16} (hd : inSibBlock d l l')
    (M : Finset Z) {a b : Finset Z × Finset Z} (ha : a ∈ pairs M) (hb : b ∈ pairs Mᶜ) :
    cmean l l' (a.1 ∪ b.1) (a.2 ∪ b.2) (fun r => umean (Z → R) fun w => g (ownTot word c l M r w)) =
      cell14 word ν d a.1.card a.2.card (M.card - a.1.card - a.2.card) (decide (0 < b.2.card))
        ((Mᶜ).card - b.1.card - b.2.card) := by
  have hl : l' ≠ l := fun h => not_sib_self d l (h ▸ hd)
  simp_rw [umean_ownTot g ν hν]
  rw [cmean, sum_comm, sum_div, cell14]
  refine sum_congr rfl fun t _ => ?_
  have h := core14 hd M ha hb (act t) fun x => pr word l x t
  rw [cmean] at h
  rw [← mul_sum, mul_div_assoc, h, pr_self hcap, pr_sib hcap hd, pr_sum hcap l _ (by simp)]
  have e : ∀ j : Fin 4, (((univ.filter fun x => x ≠ l ∧ x ≠ l').filter fun x =>
      inSibBlock j l x).card : ℚ) = (2 : ℚ) ^ (3 - j.val) - if j = d then 1 else 0 := by
    intro j
    have h := card_sib' j l l' hl
    simp only [sib_iff d j l l' hd] at h
    have h' := congrArg (Nat.cast (R := ℚ)) h
    push_cast at h'
    rw [← h', add_sub_cancel_right]
  simp_rw [e]
  ring

theorem cmean_cell15 [Nonempty R] (hcap : ∀ x d, word x d ≤ c d) (g ν : G c → ℚ)
    (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0) (l : Fin 16)
    (M : Finset Z) {V V' : Finset Z} (hV : V ⊆ M) (hV' : V' ⊆ Mᶜ) :
    cmean' l (V ∪ V') (fun r => umean (Z → R) fun w => g (ownTot word c l M r w)) =
      cell15 word ν V.card (M.card - V.card) ((Mᶜ).card - V'.card) := by
  simp_rw [umean_ownTot g ν hν]
  rw [cmean', sum_comm, sum_div, cell15]
  refine sum_congr rfl fun t _ => ?_
  have h := core15 l M hV hV' (act t) fun x => pr word l x t
  rw [cmean'] at h
  rw [← mul_sum, mul_div_assoc, h, pr_self hcap, pr_sum hcap l _ (by simp)]
  simp only [card_sib]
  push_cast
  ring

theorem umean_if (A : Type*) [Fintype A] (p : Prop) [Decidable p] (f : A → ℚ) :
    umean A (fun a => if p then f a else 0) = if p then umean A f else 0 := by
  split_ifs <;> simp [umean]

theorem coll {N j : ℕ} (hj : j ≤ N) (F : ℕ → ℕ → ℚ) :
    ∑ v ∈ range (N + 1), ∑ v' ∈ range (N + 1), (if v + v' = j then F v v' else 0) =
      ∑ v ∈ range (j + 1), F v (j - v) := by
  rw [← sum_subset (range_mono (Nat.succ_le_succ hj))]
  · refine sum_congr rfl fun v hv => ?_
    rw [mem_range] at hv
    rw [sum_eq_single (j - v)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro h; rw [mem_range] at h; omega
  · intro v _ hv
    rw [mem_range] at hv
    exact sum_eq_zero fun b _ => if_neg (by omega)

/-- **Table `k`.** Terms with `v > m` or `j - v > f` are zero. -/
theorem k_table [Nonempty R] (hcap : ∀ x d, word x d ≤ c d) (g ν : G c → ℚ)
    (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0) (l : Fin 16) (M : Finset Z) {m f : ℕ}
    (hm : M.card = m) (hf : Fintype.card Z - m = f) (j : ℕ) :
    umean (Z → Fin 16) (fun r => umean (Z → R) fun w =>
        if (univ.filter fun i => r i = l).card = j then g (ownTot word c l M r w) else 0) =
      ∑ v ∈ range (j + 1), (m.choose v : ℚ) * (f.choose (j - v) : ℚ) *
        (15 ^ (Fintype.card Z - j) / 16 ^ Fintype.card Z) * cell15 word ν v (m - v) (f - (j - v)) := by
  have hf' : (Mᶜ).card = f := by rw [card_compl, hm, hf]
  simp_rw [umean_if]
  rw [umean_cells' M l]
  have h1 : M.card ≤ Fintype.card Z + j := (card_le_univ M).trans (Nat.le_add_right _ _)
  have h2 : (Mᶜ).card ≤ Fintype.card Z + j := (card_le_univ _).trans (Nat.le_add_right _ _)
  rw [sum_congr rfl fun V hV => (sum_congr rfl fun V' hV' => by
    rw [cmean_cell15 hcap g ν hν l M (mem_powerset.mp hV) (mem_powerset.mp hV')]).trans
      (sum_sub_card _ h2 fun v' => if V.card + v' = j then 15 ^ (Fintype.card Z - j) /
        16 ^ Fintype.card Z * cell15 word ν V.card (M.card - V.card) ((Mᶜ).card - v') else 0),
    sum_sub_card M h1 fun v => ∑ v' ∈ range (Fintype.card Z + j + 1), ((Mᶜ).card.choose v' : ℚ) *
      if v + v' = j then 15 ^ (Fintype.card Z - j) /
        16 ^ Fintype.card Z * cell15 word ν v (M.card - v) ((Mᶜ).card - v') else 0]
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [coll (Nat.le_add_left _ _), hm, hf']
  exact sum_congr rfl fun v _ => by ring

/-- **Table `A`.** Terms with `v + b > m` or `(j - v) + (k - b) > f` are zero. -/
theorem A_table [Nonempty R] (hcap : ∀ x d, word x d ≤ c d) (g ν : G c → ℚ)
    (hν : ∀ s, g s = ∑ t, if s ≤ t then ν t else 0) {d : Fin 4} {l l' : Fin 16} (hd : inSibBlock d l l')
    (M : Finset Z) {m f : ℕ} (hm : M.card = m) (hf : Fintype.card Z - m = f) (j k : ℕ) :
    umean (Z → Fin 16) (fun r => umean (Z → R) fun w =>
        if (univ.filter fun i => r i = l).card = j ∧ (univ.filter fun i => r i = l').card = k
          then g (ownTot word c l M r w) else 0) =
      ∑ v ∈ range (j + 1), ∑ b ∈ range (k + 1), (m.choose v : ℚ) * ((m - v).choose b : ℚ) *
        (f.choose (j - v) : ℚ) * ((f - (j - v)).choose (k - b) : ℚ) *
        (14 ^ (Fintype.card Z - j - k) / 16 ^ Fintype.card Z) *
        cell14 word ν d v b (m - v - b) (decide (0 < k - b)) (f - (j - v) - (k - b)) := by
  have hl : l' ≠ l := fun h => not_sib_self d l (h ▸ hd)
  have hf' : (Mᶜ).card = f := by rw [card_compl, hm, hf]
  simp_rw [umean_if]
  rw [umean_cells M hl]
  set N := Fintype.card Z + j + k
  have h1 : M.card ≤ N := (card_le_univ M).trans (by omega)
  have h2 : (Mᶜ).card ≤ N := (card_le_univ _).trans (by omega)
  let Y : ℕ → ℕ → ℕ → ℕ → ℚ := fun v b v' b' => 14 ^ (Fintype.card Z - j - k) / 16 ^ Fintype.card Z *
    cell14 word ν d v b (M.card - v - b) (decide (0 < b')) ((Mᶜ).card - v' - b')
  rw [sum_congr rfl fun a ha => (sum_congr rfl fun b hb => by
    rw [cmean_cell14 hcap g ν hν hd M ha hb]).trans
      (sum_pairs_card _ h2 fun v' b' => if a.1.card + v' = j ∧ a.2.card + b' = k then
        Y a.1.card a.2.card v' b' else 0),
    sum_pairs_card M h1 fun v b => ∑ v' ∈ range (N + 1), ∑ b' ∈ range (N + 1),
      ((Mᶜ).card.choose v' : ℚ) * (((Mᶜ).card - v').choose b' : ℚ) *
        if v + v' = j ∧ b + b' = k then Y v b v' b' else 0]
  rw [hm, hf']
  let X : ℕ → ℕ → ℕ → ℕ → ℚ := fun v v' b b' => (m.choose v : ℚ) * ((m - v).choose b : ℚ) *
    ((f.choose v' : ℚ) * ((f - v').choose b' : ℚ) * Y v b v' b')
  calc _ = ∑ v ∈ range (N + 1), ∑ v' ∈ range (N + 1), (if v + v' = j then
        ∑ b ∈ range (N + 1), ∑ b' ∈ range (N + 1), (if b + b' = k then X v v' b b' else 0) else 0) := by
        refine sum_congr rfl fun v _ => ?_
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun v' _ => ?_
        by_cases h : v + v' = j
        · simp only [h, true_and, if_true, X, mul_ite, mul_zero]
        · simp [h]
    _ = _ := by
        rw [coll (by omega) fun v v' => ∑ b ∈ range (N + 1), ∑ b' ∈ range (N + 1),
          (if b + b' = k then X v v' b b' else 0)]
        refine sum_congr rfl fun v _ => ?_
        rw [coll (by omega) fun b b' => X v (j - v) b b']
        refine sum_congr rfl fun b _ => ?_
        simp only [X, Y, hm, hf']
        ring

end Tables
end ShrincsGolfCandidate.M167_2832.FracTable
