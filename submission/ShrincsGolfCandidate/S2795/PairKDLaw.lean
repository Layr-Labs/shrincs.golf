import ShrincsGolfCandidate.S2795.PairLaw3
import ShrincsGolfCandidate.S2795.PairDef

/-!
# Two-leaf counting lemma (`DLaw.lean`)

As `Law2.count`, with any weight `w` per leaf in place of `Y` per hit at `l`. With weight `Y` at `l`, `V` at a second leaf `m` that parts from
`l` at level `d`, and 1 elsewhere, the two one-signature sums are explicit: `own2` and `foreign2`.
-/

namespace P512S

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Finset

section
attribute [local instance 10] Classical.propDecidable

/-- Other signatures, any weight per leaf. -/
noncomputable def FW (l : Leaf) (S : Finset (Fin 3)) (w : Leaf → ℤ) (b : ℕ) : ℤ :=
  ∑ Q ∈ S.powerset, (-1) ^ Q.card * ∑ A ∈ (DQ l Q).powerset, (-1) ^ A.card * (∑ x, if x ∈ A then 0 else w x) ^ b

theorem foreignW {F : Type} [Fintype F] [DecidableEq F] (l : Leaf) (S : Finset (Fin 3)) (w : Leaf → ℤ) :
    ∑ r : F → Leaf, ind (∀ d ∈ S, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * ∏ i, w (r i) = FW l S w (Fintype.card F) := by
  have h1 : ∀ r : F → Leaf, ind (∀ d ∈ S, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) =
      ∑ Q ∈ S.powerset, (-1) ^ Q.card * ∑ A ∈ (DQ l Q).powerset, (-1) ^ A.card * ∏ i, ind (r i ∉ A) := fun r => by
    rw [ie]
    refine sum_congr rfl fun Q _ => ?_
    congr 1
    have e : (∀ d ∈ Q, ∀ x ∈ Dl l d, ∃ i, r i = x) ↔ ∀ x ∈ DQ l Q, ¬ ∀ i, r i ≠ x := by
      simp only [DQ, mem_filter, mem_univ, true_and]
      constructor
      · rintro h x ⟨d, hd, hx⟩ h'
        obtain ⟨i, hi⟩ := h d hd x hx
        exact h' i hi
      · intro h d hd x hx
        by_contra h'
        exact h x ⟨d, hd, hx⟩ fun i hi => h' ⟨i, hi⟩
    rw [ind_iff e, ie]
    refine sum_congr rfl fun A _ => ?_
    rw [← ind_all]
    congr 1
    exact ind_iff ⟨fun h i _ hi => h _ hi i rfl, fun h x hx i hi => h i (mem_univ i) (hi ▸ hx)⟩
  have h2 : ∀ A : Finset Leaf, ∑ r : F → Leaf, (∏ i, ind (r i ∉ A)) * ∏ i, w (r i) =
      (∑ x, if x ∈ A then 0 else w x) ^ Fintype.card F := fun A => by
    simp_rw [← prod_mul_distrib]
    rw [sum_fn fun x => ind (x ∉ A) * w x]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ A <;> simp [ind, h]
  unfold FW
  simp_rw [h1, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  simp_rw [mul_assoc, ← mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum, h2 A]

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **Counting lemma, any weight per leaf**: the sum over all outcomes of any function `g` of the thresholds and of `∏ w (leaf)`. -/
theorem countW (M : Finset Z) (l : Leaf) (w : Leaf → ℤ) (g : ℕ → ℕ → ℕ → ℤ) (h0 : ∀ b c, g 10 b c = 0) (h1 : ∀ a c, g a 10 c = 0)
    (h2 : ∀ a b, g a b 8 = 0) : ∑ r : Z → Leaf, ∑ v : M → Wd, g (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) * ∏ i, w (r i) =
    ∑ a ∈ range 10, ∑ b ∈ range 10, ∑ c ∈ range 8, nu g a b c *
      ((∑ p : Leaf × Wd, ind (okS ![a, b, c] l p.1 p.2) * w p.1) ^ M.card * FW l (fl a b c) w (Fintype.card Z - M.card)) := by
  have c0 : ∀ r v, tau M l r v 0 ≤ 9 := fun r v => tau_cap M l r v 0
  have c1 : ∀ r v, tau M l r v 1 ≤ 9 := fun r v => tau_cap M l r v 1
  have c2 : ∀ r v, tau M l r v 2 ≤ 7 := fun r v => tau_cap M l r v 2
  simp_rw [fun r v => mob g h0 h1 h2 ((c0 r v).trans (by norm_num : 9 ≤ 10)) ((c1 r v).trans (by norm_num : 9 ≤ 10))
    ((c2 r v).trans (by norm_num : 7 ≤ 8)), sum_mul]
  have sw : ∀ (n : ℕ) (F : (Z → Leaf) → (M → Wd) → ℕ → ℤ), ∑ r, ∑ v, ∑ a ∈ range n, F r v a =
      ∑ a ∈ range n, ∑ r, ∑ v, F r v a := fun n F => by
    rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
  rw [sw]
  refine sum_congr rfl fun a ha => ?_
  rw [sw]
  refine sum_congr rfl fun b hb => ?_
  rw [sw]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at ha hb hc
  simp_rw [mul_assoc (nu g a b c), ← mul_sum]
  congr 1
  let t : Fin 3 → ℕ := ![a, b, c]
  have ht : ∀ j, t j ≤ cp j + 1 := fun j => by fin_cases j <;> simp [t, cp] <;> omega
  let O : (M → Leaf × Wd) → ℤ := fun p => ∏ i, (ind (okS t l (p i).1 (p i).2) * w (p i).1)
  let Fo : ({i // i ∉ M} → Leaf) → ℤ := fun r => ind (∀ d ∈ fl a b c, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * ∏ i, w (r i)
  have e : ∀ (r : Z → Leaf) (v : M → Wd), ind (tau M l r v 0 ≤ a) * ind (tau M l r v 1 ≤ b) * ind (tau M l r v 2 ≤ c) *
      ∏ i, w (r i) = O (fun i => (r i, v i)) * Fo fun i => r i := fun r v => by
    have h := tau_le M l r v t ht
    rw [← ind_and, ← ind_and, ind_iff (show _ ↔ ∀ j, tau M l r v j ≤ t j by
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp [t, and_assoc]), ind_iff h, ind_and, ind_all,
      prod_split M]
    simp only [O, Fo, prod_mul_distrib]
    simp only [fl, t]
    ring
  simp_rw [e, ← sum_mul]
  have e2 := Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ M) fun _ : Z => Leaf)
    (fun r => (∑ v : M → Wd, O fun i => (r i, v i)) * Fo fun i => r i)
    (fun q => (∑ v : M → Wd, O fun i => (q.1 i, v i)) * Fo q.2) fun r => rfl
  rw [e2, Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← sum_mul, foreignW, Fintype.card_subtype_compl, Fintype.card_coe]
  congr 1
  have e3 := Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow M (fun _ => Leaf) fun _ => Wd) O
    (fun q => O fun i => (q.1 i, q.2 i)) fun p => rfl
  rw [Fintype.sum_prod_type] at e3
  rw [← e3]
  have e4 := sum_fn (F := M) fun p : Leaf × Wd => ind (okS t l p.1 p.2) * w p.1
  rw [Fintype.card_coe] at e4
  exact e4

/-! ### Two marked leaves -/

/-- Weight `Y` at `l`, `V` at `m`. -/
noncomputable def w2 (l m : Leaf) (Y V : ℤ) (x : Leaf) : ℤ := (if x = l then Y else 1) * if x = m then V else 1

theorem w2_prod {F : Type} [Fintype F] (r : F → Leaf) (l m : Leaf) (Y V : ℤ) :
    ∏ i, w2 l m Y V (r i) = Y ^ (univ.filter fun i => r i = l).card * V ^ (univ.filter fun i => r i = m).card := by
  rw [pow_hits, pow_hits, ← prod_mul_distrib]; rfl

/-- Words of one own signature at a leaf that parts at level `d`. -/
def wd (d a b c : ℕ) : ℕ := if d = 0 then (if 8 < a then Tc 9 9 7 else 0) else if d = 1 then (if 8 < b then Tc a 9 7 else 0) else
  if 6 < c then Tc a b 7 else 0

theorem dvl_agree : ∀ l m : Leaf, l ≠ m → dvl l m < 3 ∧ ¬ agree 3 l m ∧ (agree 2 l m ↔ dvl l m = 2) ∧ (agree 1 l m ↔ dvl l m ≠ 0) := by
  decide +kernel
theorem mem_Dl2 : ∀ l m : Leaf, l ≠ m → ∀ d : Fin 3, m ∈ Dl l d ↔ d.val = dvl l m := by decide +kernel
theorem mem_DQ2 (l m : Leaf) (h : l ≠ m) (Q : Finset (Fin 3)) : m ∈ DQ l Q ↔ ∃ d ∈ Q, d.val = dvl l m := by
  simp only [DQ, mem_filter, mem_univ, true_and, mem_Dl2 l m h]

theorem own2 (a b c : ℕ) {l m : Leaf} (h : l ≠ m) (Y V : ℤ) : ∑ p : Leaf × Wd, ind (okS ![a, b, c] l p.1 p.2) * w2 l m Y V p.1 =
    Tc a b c * Y + pbn a b c + wd (dvl l m) a b c * (V - 1) := by
  have e : ∀ p : Leaf × Wd, ind (okS ![a, b, c] l p.1 p.2) * w2 l m Y V p.1 =
      ind (okS ![a, b, c] l p.1 p.2) * (if p.1 = l then Y else 1) + if p.1 = m then ind (okS ![a, b, c] l m p.2) * (V - 1) else 0 := fun p => by
    unfold w2
    by_cases hm : p.1 = m
    · rw [hm, if_neg h.symm, if_pos rfl, if_pos rfl]; ring
    · rw [if_neg hm, if_neg hm]; ring
  simp_rw [e]
  rw [sum_add_distrib, own_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true]
  rw [← sum_mul, own_leaf]
  obtain ⟨h4, h3, h2, h1⟩ := dvl_agree l m h
  simp only [h3, h2, h1, if_false, wd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 2
  generalize dvl l m = d at h4
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp <;> congr

/-- Other signatures; the second leaf parts at level `d`. -/
noncomputable def F2 (d : ℕ) (S : Finset (Fin 3)) (b : ℕ) (Y V : ℤ) : ℤ :=
  ∑ Q ∈ S.powerset, (-1) ^ Q.card * ∑ j ∈ range 7, if (∃ e ∈ Q, e.val = d) then
    (nQ Q - 1).choose j * ((-1) ^ j * ((Y + V + 6 - j) ^ b - (Y + 6 - j) ^ b)) else (nQ Q).choose j * ((-1) ^ j * (Y + V + 6 - j) ^ b)

theorem sumA (A : Finset Leaf) {l m : Leaf} (h : l ≠ m) (hl : l ∉ A) (Y V : ℤ) : (∑ x, if x ∈ A then 0 else w2 l m Y V x) =
    if m ∈ A then Y + 7 - A.card else Y + V + 6 - A.card := by
  have e : ∀ x : Leaf, (if x ∈ A then 0 else w2 l m Y V x) = (if x = l then Y - 1 else 0) + (if x = m then (if m ∈ A then 0 else V - 1) else 0) +
      (1 - if x ∈ A then 1 else 0) := fun x => by
    unfold w2
    by_cases h1 : x = l
    · subst h1; simp [hl, h]
    · by_cases h2 : x = m
      · subst h2; by_cases h3 : x ∈ A <;> simp [h1, h3]
      · by_cases h3 : x ∈ A <;> simp [h1, h2, h3]
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_ite_eq' univ l, if_pos (mem_univ l), sum_ite_eq' univ m, if_pos (mem_univ m),
    ← sum_filter, filter_mem_eq_inter, univ_inter]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  split_ifs <;> push_cast <;> ring

theorem nQ7 : ∀ Q, nQ Q ≤ 7 ∧ (nQ Q ≤ 6 ∨ Q = univ) := by decide +kernel
theorem nQ6 (l m : Leaf) (h : l ≠ m) (Q : Finset (Fin 3)) : (m ∈ DQ l Q → nQ Q - 1 ≤ 6) ∧ (m ∉ DQ l Q → nQ Q ≤ 6) := by
  refine ⟨fun _ => by have := (nQ7 Q).1; omega, fun hm => (nQ7 Q).2.resolve_right fun hQ => hm ?_⟩
  rw [mem_DQ2 l m h, hQ]
  exact ⟨⟨dvl l m, (dvl_agree l m h).1⟩, mem_univ _, rfl⟩

theorem foreign2 {l m : Leaf} (h : l ≠ m) (S : Finset (Fin 3)) (b : ℕ) (Y V : ℤ) : FW l S (w2 l m Y V) b = F2 (dvl l m) S b Y V := by
  unfold FW F2
  refine sum_congr rfl fun Q _ => ?_
  congr 1
  have pw : ∀ (B : Finset Leaf) (f : ℕ → ℤ), B.card ≤ 6 → ∑ A ∈ B.powerset, (-1) ^ A.card * f A.card =
      ∑ j ∈ range 7, B.card.choose j * ((-1) ^ j * f j) := fun B f hB => by
    have := sum_powerset_apply_card (fun j => (-1 : ℤ) ^ j * f j) (x := B)
    simp only [nsmul_eq_mul] at this
    rw [this]
    exact sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj; omega)]; simp
  have hl := not_mem_DQ l Q
  obtain ⟨n1, n2⟩ := nQ6 l m h Q
  by_cases hm : m ∈ DQ l Q
  · simp only [if_pos ((mem_DQ2 l m h Q).mp hm)]
    have cE : ((DQ l Q).erase m).card = nQ Q - 1 := by rw [card_erase_of_mem hm, card_DQ]
    rw [← insert_erase hm, sum_powerset_insert (notMem_erase m _), ← cE]
    have e1 : ∀ A ∈ ((DQ l Q).erase m).powerset, (-1 : ℤ) ^ A.card * (∑ x, if x ∈ A then 0 else w2 l m Y V x) ^ b =
        (-1) ^ A.card * (fun j : ℕ => (Y + V + 6 - j) ^ b) A.card := fun A hA => by
      have hA := mem_powerset.mp hA
      rw [sumA A h (fun h' => hl (mem_of_mem_erase (hA h'))), if_neg fun h' => notMem_erase m _ (hA h')]
    have e2 : ∀ A ∈ ((DQ l Q).erase m).powerset, (-1 : ℤ) ^ (insert m A).card * (∑ x, if x ∈ insert m A then 0 else w2 l m Y V x) ^ b =
        (-1) ^ A.card * (fun j : ℕ => - (Y + 6 - j) ^ b) A.card := fun A hA => by
      have hA := mem_powerset.mp hA
      have hmA : m ∉ A := fun h' => notMem_erase m _ (hA h')
      rw [sumA _ h (fun h' => (mem_insert.mp h').elim h fun h' => hl (mem_of_mem_erase (hA h'))), if_pos (mem_insert_self m A),
        card_insert_of_notMem hmA]
      push_cast
      rw [show Y + 7 - ((A.card : ℤ) + 1) = Y + 6 - A.card by ring]
      ring
    rw [sum_congr rfl e1, sum_congr rfl e2, pw _ (fun j : ℕ => (Y + V + 6 - j) ^ b) (cE ▸ n1 hm),
      pw _ (fun j : ℕ => - (Y + 6 - j) ^ b) (cE ▸ n1 hm), ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  · simp only [if_neg fun h' => hm ((mem_DQ2 l m h Q).mpr h')]
    have e1 : ∀ A ∈ (DQ l Q).powerset, (-1 : ℤ) ^ A.card * (∑ x, if x ∈ A then 0 else w2 l m Y V x) ^ b =
        (-1) ^ A.card * (fun j : ℕ => (Y + V + 6 - j) ^ b) A.card := fun A hA => by
      have hA := mem_powerset.mp hA
      rw [sumA A h (fun h' => hl (hA h')), if_neg fun h' => hm (hA h')]
    rw [sum_congr rfl e1, pw _ (fun j : ℕ => (Y + V + 6 - j) ^ b) ((card_DQ l Q).symm ▸ n2 hm), card_DQ]

/-- **Counting lemma for two leaves.** -/
theorem count2 (M : Finset Z) {l m : Leaf} (h : l ≠ m) (Y V : ℤ) (g : ℕ → ℕ → ℕ → ℤ) (h0 : ∀ b c, g 10 b c = 0) (h1 : ∀ a c, g a 10 c = 0)
    (h2 : ∀ a b, g a b 8 = 0) : ∑ r : Z → Leaf, ∑ v : M → Wd, g (tau M l r v 0) (tau M l r v 1) (tau M l r v 2) *
      (Y ^ (univ.filter fun i => r i = l).card * V ^ (univ.filter fun i => r i = m).card) =
    ∑ a ∈ range 10, ∑ b ∈ range 10, ∑ c ∈ range 8, nu g a b c *
      ((Tc a b c * Y + pbn a b c + wd (dvl l m) a b c * (V - 1)) ^ M.card * F2 (dvl l m) (fl a b c) (Fintype.card Z - M.card) Y V) := by
  have := countW M l (w2 l m Y V) g h0 h1 h2
  simp only [w2_prod, own2 _ _ _ h, foreign2 h] at this
  exact this
end
end P512S
