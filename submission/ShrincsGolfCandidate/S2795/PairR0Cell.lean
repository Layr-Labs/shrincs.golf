import ShrincsGolfCandidate.S2795.PairR0Grp
/-! Round 0: classes of the cells (group, leaf), state after the round, number of cells in the other groups. -/
namespace P512S
set_option linter.unusedSectionVars false
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g : ℕ}

/-- Class of a cell that is not in an own group; `s`, `s'`: parity as `t`, as `t'`. -/
def ca (s s' : Bool) (l m x : L16) : Fin 8 := if s = true ∧ x = l then 2 else if s' = true ∧ x = m then 3 else
  if x.val % 4 = l.val % 4 ∨ x.val % 4 = m.val % 4 then (if l.val % 4 = m.val % 4 then 4 else if x.val % 4 = l.val % 4 then 5 else 6) else 7
def clF (t t' c : Own1 n) : Fin 8 := if c = t then 0 else if c = t' then 1 else ca (decide (c.1.val % 2 = t.1.val % 2)) (decide (c.1.val % 2 = t'.1.val % 2)) t.2 t'.2 c.2
/-- Relations M and P2: one group after the round. -/
def cm (s : Bool) (l x : L16) : Fin 8 := if s = true ∧ x = l then 2 else if x.val % 4 = l.val % 4 then 5 else 7
def clM (t t' c : Own1 n) : Fin 8 := if c = t then 0 else if c = t' then 1 else cm (decide (c.1.val % 2 = t.1.val % 2)) t.2 c.2

theorem cntJ (cl : Own1 n → Fin 8) {Q : Own1 n → Prop} [DecidablePred Q] (J : Finset (Fin 8)) (h : ∀ c, Q c ↔ cl c ∈ J) (p : I → Own1 n) :
    (univ.filter fun i => Q (p i)).card = ∑ j ∈ J, nc cl univ p j := by
  rw [card_eq_sum_card_fiberwise (t := J) (f := fun i => cl (p i)) fun i hi => (h _).mp (mem_filter.mp hi).2]
  refine sum_congr rfl fun j hj => ?_
  unfold nc hs fib
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, h]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hj, h⟩⟩

theorem nc_zero {cl : Own1 n → Fin 8} {j : Fin 8} (h : ∀ c, cl c ≠ j) (S : Finset I) (p : I → Own1 n) : nc cl S p j = 0 := by
  unfold nc hs; rw [card_eq_zero]; exact filter_false_of_mem fun i _ hi => h (p i) (mem_filter.mp hi).2

/-- State after round 0, different groups. -/
theorem stF {t t' : Own1 n} (hg : ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2)) (p : I → Own1 n) :
    s1A p t = nc (clF t t') univ p 0 ∧ s1A p t' = nc (clF t t') univ p 1 ∧ (c1G p t).card = nc (clF t t') univ p 0 + nc (clF t t') univ p 2 ∧
      (c1G p t').card = nc (clF t t') univ p 1 + nc (clF t t') univ p 3 := by
  have hne : t ≠ t' := fun e => hg (by rw [e]; exact ⟨rfl, rfl⟩)
  have hg' : ¬ (t'.1.val % 2 = t.1.val % 2 ∧ t'.2 = t.2) := fun h => hg ⟨h.1.symm, h.2.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold s1A c1A
    have := cntJ (clF t t') (Q := fun c => c = t) {0} (fun c => by simp only [clF, ca, mem_singleton]; split_ifs <;> simp_all) p
    simpa using this
  · unfold s1A c1A
    have := cntJ (clF t t') (Q := fun c => c = t') {1} (fun c => by simp only [clF, ca, mem_singleton]; split_ifs <;> simp_all) p
    simpa using this
  · unfold c1G
    have := cntJ (clF t t') (Q := fun c => c.1.val % 2 = t.1.val % 2 ∧ c.2 = t.2) {0, 2} (fun c => by
      simp only [clF, ca, mem_insert, mem_singleton, decide_eq_true_eq]; split_ifs <;> simp_all) p
    rw [sum_pair (by decide)] at this; simpa using this
  · unfold c1G
    have := cntJ (clF t t') (Q := fun c => c.1.val % 2 = t'.1.val % 2 ∧ c.2 = t'.2) {1, 3} (fun c => by
      simp only [clF, ca, mem_insert, mem_singleton, decide_eq_true_eq]; split_ifs <;> simp_all) p
    rw [sum_pair (by decide)] at this; simpa using this

theorem stH {t t' : Own1 n} (hg : ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2)) (ht : t.2.val % 4 = t'.2.val % 4) (p : I → Own1 n) :
    (c1L p t).card = nc (clF t t') univ p 0 + nc (clF t t') univ p 1 + nc (clF t t') univ p 2 + nc (clF t t') univ p 3 + nc (clF t t') univ p 4 ∧
      nc (clF t t') univ p 5 = 0 ∧ nc (clF t t') univ p 6 = 0 := by
  have z : ∀ c, clF t t' c ≠ 5 ∧ clF t t' c ≠ 6 := fun c => by simp only [clF, ca, ht]; split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · unfold c1L
    have := cntJ (clF t t') (Q := fun c => c.2.val % 4 = t.2.val % 4) {0, 1, 2, 3, 4} (fun c => by
      simp only [clF, ca, mem_insert, mem_singleton, decide_eq_true_eq]; split_ifs <;> simp_all) p
    rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at this
    simp only [this]; ring
  · exact nc_zero (fun c => (z c).1) _ _
  · exact nc_zero (fun c => (z c).2) _ _
theorem stD {t t' : Own1 n} (ht : t.2.val % 4 ≠ t'.2.val % 4) (p : I → Own1 n) :
    (c1L p t).card = nc (clF t t') univ p 0 + nc (clF t t') univ p 2 + nc (clF t t') univ p 5 ∧
      (c1L p t').card = nc (clF t t') univ p 1 + nc (clF t t') univ p 3 + nc (clF t t') univ p 6 ∧ nc (clF t t') univ p 4 = 0 := by
  have hne : t ≠ t' := fun e => ht (by rw [e])
  have ht' := ht.symm
  have z : ∀ c, clF t t' c ≠ 4 := fun c => by simp only [clF, ca, if_neg ht]; split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · unfold c1L
    have := cntJ (clF t t') (Q := fun c => c.2.val % 4 = t.2.val % 4) {0, 2, 5} (fun c => by
      simp only [clF, ca, mem_insert, mem_singleton, decide_eq_true_eq]; split_ifs <;> simp_all) p
    rw [sum_insert (by decide), sum_pair (by decide)] at this
    simp only [this]; ring
  · unfold c1L
    have := cntJ (clF t t') (Q := fun c => c.2.val % 4 = t'.2.val % 4) {1, 3, 6} (fun c => by
      simp only [clF, ca, mem_insert, mem_singleton, decide_eq_true_eq]; split_ifs <;> simp_all) p
    rw [sum_insert (by decide), sum_pair (by decide)] at this
    simp only [this]; ring
  · exact nc_zero z _ _
/-- State after round 0, one group (`t' = t` or not). -/
theorem stM {t t' : Own1 n} (hg : t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2) (p : I → Own1 n) :
    s1A p t = nc (clM t t') univ p 0 ∧ (t ≠ t' → s1A p t' = nc (clM t t') univ p 1) ∧
      (c1G p t).card = nc (clM t t') univ p 0 + nc (clM t t') univ p 1 + nc (clM t t') univ p 2 ∧
      s1H p t = nc (clM t t') univ p 5 := by
  have g : (c1G p t).card = nc (clM t t') univ p 0 + nc (clM t t') univ p 1 + nc (clM t t') univ p 2 := by
    unfold c1G
    have := cntJ (clM t t') (Q := fun c => c.1.val % 2 = t.1.val % 2 ∧ c.2 = t.2) {0, 1, 2} (fun c => by
      simp only [clM, cm, mem_insert, mem_singleton, decide_eq_true_eq]; split_ifs <;> simp_all) p
    rw [sum_insert (by decide), sum_pair (by decide)] at this
    simp only [this]; ring
  have l : (c1L p t).card = nc (clM t t') univ p 0 + nc (clM t t') univ p 1 + nc (clM t t') univ p 2 + nc (clM t t') univ p 5 := by
    unfold c1L
    have := cntJ (clM t t') (Q := fun c => c.2.val % 4 = t.2.val % 4) {0, 1, 2, 5} (fun c => by
      simp only [clM, cm, mem_insert, mem_singleton, decide_eq_true_eq]; split_ifs <;> simp_all) p
    rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at this
    simp only [this]; ring
  refine ⟨?_, fun hne => ?_, g, by unfold s1H; omega⟩
  · unfold s1A c1A
    have := cntJ (clM t t') (Q := fun c => c = t) {0} (fun c => by simp only [clM, cm, mem_singleton]; split_ifs <;> simp_all) p
    simpa using this
  · unfold s1A c1A
    have := cntJ (clM t t') (Q := fun c => c = t') {1} (fun c => by simp only [clM, cm, mem_singleton]; split_ifs <;> simp_all) p
    simpa using this

/-! ### Cells outside the own groups -/
theorem par_card (go r : ℕ) (hr : r < 2) : (univ.filter fun w : Fin (go * 2) => w.val % 2 = r).card = go := by
  let φ : Fin go → Fin (go * 2) := fun x => ⟨2 * x.val + r, by omega⟩
  have inj : Injective φ := fun a b h => by
    have h' : 2 * a.val + r = 2 * b.val + r := congrArg Fin.val h
    exact Fin.ext (by omega)
  have : (univ.filter fun w : Fin (go * 2) => w.val % 2 = r) = (univ : Finset (Fin go)).map ⟨φ, inj⟩ := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_map, Embedding.coeFn_mk]
    refine ⟨fun h => ⟨⟨w.val / 2, by omega⟩, Fin.ext ?_⟩, ?_⟩
    · show 2 * (w.val / 2) + r = w.val; omega
    · rintro ⟨x, rfl⟩; show (2 * x.val + r) % 2 = r; omega
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- Count cells by group and leaf: `F` depends on the parity of the group only. -/
theorem cellE {go : ℕ} (cl : Own1 (go * 2) → Fin 8) (E : Finset (Own1 (go * 2))) (V : Finset (Fin (go * 2))) (hE : ∀ c, c ∈ E ↔ c.1 ∈ V) (u : Fin (go * 2)) (F : Bool → L16 → Fin 8)
    (h : ∀ c, c.1 ∈ V → cl c = F (decide (c.1.val % 2 = u.val % 2)) c.2) (j : Fin 8) : (fib cl j ∩ E).card =
      (V.filter fun w => w.val % 2 = u.val % 2).card * (univ.filter fun x => F true x = j).card + (V.filter fun w => ¬ w.val % 2 = u.val % 2).card * (univ.filter fun x => F false x = j).card := by
  have e : fib cl j ∩ E = (V.filter fun w => w.val % 2 = u.val % 2) ×ˢ (univ.filter fun x => F true x = j) ∪ (V.filter fun w => ¬ w.val % 2 = u.val % 2) ×ˢ (univ.filter fun x => F false x = j) := by
    ext c
    simp only [fib, mem_inter, mem_filter, mem_univ, true_and, mem_union, mem_product, hE]
    by_cases hc : c.1 ∈ V
    · rw [h c hc]
      by_cases hp : c.1.val % 2 = u.val % 2 <;> simp [hc, hp]
    · simp [hc]
  rw [e, card_union_of_disjoint, card_product, card_product]
  rw [disjoint_left]; intro c h1 h2
  exact (mem_filter.mp (mem_product.mp h2).1).2 (mem_filter.mp (mem_product.mp h1).1).2

/-- Other groups with the parity of `u`, and with the other parity. -/
theorem parV {go : ℕ} (u u' : Fin (go * 2)) : ((univ \ {u, u'} : Finset (Fin (go * 2))).filter fun w => w.val % 2 = u.val % 2).card = go - (if u = u' then 1 else if u'.val % 2 = u.val % 2 then 2 else 1) ∧
    ((univ \ {u, u'} : Finset (Fin (go * 2))).filter fun w => ¬ w.val % 2 = u.val % 2).card = go - if u'.val % 2 = u.val % 2 then 0 else 1 := by
  have a1 := par_card go (u.val % 2) (by omega)
  have a2 := par_card go (1 - u.val % 2) (by omega)
  have e2 : (univ.filter fun w : Fin (go * 2) => ¬ w.val % 2 = u.val % 2) = univ.filter fun w : Fin (go * 2) => w.val % 2 = 1 - u.val % 2 := by
    ext w; simp only [mem_filter, mem_univ, true_and]; omega
  have f1 : ((univ \ {u, u'} : Finset (Fin (go * 2))).filter fun w => w.val % 2 = u.val % 2) = (univ.filter fun w => w.val % 2 = u.val % 2) \ {u, u'} := by ext; simp [and_comm]
  have f2 : ((univ \ {u, u'} : Finset (Fin (go * 2))).filter fun w => ¬ w.val % 2 = u.val % 2) = (univ.filter fun w => ¬ w.val % 2 = u.val % 2) \ {u, u'} := by ext; simp [and_comm]
  rw [f1, f2, card_sdiff, card_sdiff, e2, a1, a2]
  constructor
  · congr 1
    split_ifs with h1 h2
    · subst h1; rw [card_eq_one]; exact ⟨u, by ext w; simp⟩
    · rw [inter_eq_left.mpr (by intro w; simp only [mem_insert, mem_singleton, mem_filter, mem_univ, true_and]; rintro (rfl | rfl) <;> simp [h2]), card_pair h1]
    · rw [card_eq_one]; refine ⟨u, ?_⟩; ext w; simp only [mem_inter, mem_insert, mem_singleton, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨a, b⟩ => a.resolve_right fun h => h2 (h ▸ b), fun h => by simp [h]⟩
  · congr 1
    split_ifs with h2
    · rw [card_eq_zero]; ext w; simp only [mem_inter, mem_insert, mem_singleton, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, b⟩ <;> omega
    · rw [card_eq_one]; refine ⟨u', ?_⟩; ext w; simp only [mem_inter, mem_insert, mem_singleton, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨rfl | rfl, b⟩
        · omega
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, by omega⟩
end P512S
