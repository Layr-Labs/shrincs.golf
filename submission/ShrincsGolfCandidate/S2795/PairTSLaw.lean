import ShrincsGolfCandidate.S2795.PairKDSound
import ShrincsGolfCandidate.S2795.PairMFin

/-!
# Two target leaves of one owner: counting lemma (`TLaw.lean`)

The product of the covered words at two leaves is expanded over two grids of thresholds. One own signature has an explicit weight `UU` under both
grid points, the other signatures leave sibling sets open at both leaves (`FF`).
-/
namespace P512S
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open Finset
section
attribute [local instance 10] Classical.propDecidable

/-! ### One own signature -/
/-- Number of common levels. -/
def lv (l x : Leaf) : ℕ := if agree 3 l x then 3 else if agree 2 l x then 2 else if agree 1 l x then 1 else 0
theorem lv_ok : ∀ (l x : Leaf) (j : Fin 4), agree j l x ↔ j.val ≤ lv l x := by decide +kernel
theorem lv3 : ∀ l x : Leaf, x = l ↔ lv l x = 3 := by decide +kernel
/-- Common levels of all leaves with `l` and with `m`, by distance of `l` and `m`. -/
def PT : ℕ → List (ℕ × ℕ)
  | 0 => [(3, 0), (2, 0), (1, 0), (1, 0), (0, 3), (0, 2), (0, 1), (0, 1)]
  | 1 => [(3, 1), (2, 1), (1, 3), (1, 2), (0, 0), (0, 0), (0, 0), (0, 0)]
  | _ => [(3, 2), (2, 3), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0)]
theorem PT_ok : ∀ l m : Leaf, l ≠ m → ((List.finRange 8).map fun x => (lv l x, lv m x)).Perm (PT (dvl l m)) := by decide +kernel

theorem okS_lv (t : Fin 3 → ℕ) (l x : Leaf) (w : Wd) : okS t l x w ↔ (∀ j : Fin 3, t j ≤ cp j → j.val ≠ lv l x) ∧ ∀ j : Fin 3, j.val < lv l x → dig w j < t j := by
  unfold okS
  rw [← forall_and]
  refine forall_congr' fun j => ?_
  have h1 := lv_ok l x ⟨j, by omega⟩
  have h2 := lv_ok l x ⟨j + 1, by omega⟩
  simp only at h1 h2
  rw [h1, h2, Nat.succ_le_iff]
  refine and_congr (imp_congr_right fun _ => ?_) Iff.rfl
  omega

/-- Threshold of level `j` for an own signature with `p` common levels with `l` and `q` with `m`. -/
def eT (t u : Fin 3 → ℕ) (p q : ℕ) (j : Fin 3) : ℕ := min (if j.val < p then t j else cp j + 1) (if j.val < q then u j else cp j + 1)
/-- Words of one own signature at such a leaf. -/
def LW (t u : Fin 3 → ℕ) (p q : ℕ) : ℕ :=
  if (∀ j : Fin 3, t j ≤ cp j → j.val ≠ p) ∧ ∀ j : Fin 3, u j ≤ cp j → j.val ≠ q then Tc (eT t u p q 0) (eT t u p q 1) (eT t u p q 2) else 0

theorem leaf2 (t u : Fin 3 → ℕ) (l m x : Leaf) : ∑ w, ind (okS t l x w) * ind (okS u m x w) = LW t u (lv l x) (lv m x) := by
  unfold LW
  split_ifs with h
  · unfold Tc
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    have e : ∀ j : Fin 3, ((j.val < lv l x → dig w j < t j) ∧ (j.val < lv m x → dig w j < u j)) ↔ dig w j < eT t u (lv l x) (lv m x) j := fun j => by
      have := dig_le w j
      unfold eT
      split_ifs <;> simp_all <;> omega
    have e2 : (okS t l x w ∧ okS u m x w) ↔ dig w 0 < eT t u (lv l x) (lv m x) 0 ∧ dig w 1 < eT t u (lv l x) (lv m x) 1 ∧ dig w 2 < eT t u (lv l x) (lv m x) 2 := by
      rw [okS_lv, okS_lv, and_iff_right h.1, and_iff_right h.2, ← forall_and]
      simp only [e]
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp
    rw [← ind_and, ind_iff e2]
    by_cases h' : dig w 0 < eT t u (lv l x) (lv m x) 0 ∧ dig w 1 < eT t u (lv l x) (lv m x) 1 ∧ dig w 2 < eT t u (lv l x) (lv m x) 2
    · rw [ind_t h', if_pos h']
    · rw [ind_f h', if_neg h']
  · rw [Nat.cast_zero]
    refine sum_eq_zero fun w _ => ?_
    rw [← ind_and]
    refine ind_f fun h' => h ?_
    rw [okS_lv, okS_lv] at h'
    exact ⟨h'.1.1, h'.2.1⟩

/-- Weight of one own signature under the grid points `t` at `l` and `u` at `m`. -/
def UU (d : ℕ) (t u : Fin 3 → ℕ) (Y V : ℤ) : ℤ :=
  ((PT d).map fun k => (LW t u k.1 k.2 : ℤ) * ((if k.1 = 3 then Y else 1) * if k.2 = 3 then V else 1)).sum

theorem ownT (t u : Fin 3 → ℕ) {l m : Leaf} (h : l ≠ m) (Y V : ℤ) :
    ∑ p : Leaf × Wd, ind (okS t l p.1 p.2) * ind (okS u m p.1 p.2) * w2 l m Y V p.1 = UU (dvl l m) t u Y V := by
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_mul, leaf2]
  unfold UU
  rw [← ((PT_ok l m h).map _).sum_eq, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  refine sum_congr rfl fun x _ => ?_
  unfold w2
  simp only [Function.comp, ← lv3]

/-! ### Other signatures -/
/-- All leaves of `B` are hit. -/
noncomputable def HB (w : Leaf → ℤ) (b : ℕ) (B : Finset Leaf) : ℤ := ∑ A ∈ B.powerset, (-1) ^ A.card * (∑ x, if x ∈ A then 0 else w x) ^ b

theorem hitB {F : Type} [Fintype F] [DecidableEq F] (w : Leaf → ℤ) (B : Finset Leaf) :
    ∑ r : F → Leaf, ind (∀ x ∈ B, ∃ i, r i = x) * ∏ i, w (r i) = HB w (Fintype.card F) B := by
  have h1 : ∀ r : F → Leaf, ind (∀ x ∈ B, ∃ i, r i = x) = ∑ A ∈ B.powerset, (-1) ^ A.card * ∏ i, ind (r i ∉ A) := fun r => by
    have e : (∀ x ∈ B, ∃ i, r i = x) ↔ ∀ x ∈ B, ¬ ∀ i, r i ≠ x := by simp
    rw [ind_iff e, ie]
    refine sum_congr rfl fun A _ => ?_
    rw [← ind_all]
    congr 1
    exact ind_iff ⟨fun h i _ hi => h _ hi i rfl, fun h x hx i hi => h i (mem_univ i) (hi ▸ hx)⟩
  unfold HB
  simp_rw [h1, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum]
  congr 1
  simp_rw [← prod_mul_distrib]
  rw [sum_fn fun x => ind (x ∉ A) * w x]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ A <;> simp [ind, h]

theorem foreignT {F : Type} [Fintype F] [DecidableEq F] (l m : Leaf) (S T : Finset (Fin 3)) (w : Leaf → ℤ) :
    ∑ r : F → Leaf, ind (∀ d ∈ S, ¬ ∀ x ∈ Dl l d, ∃ i, r i = x) * ind (∀ d ∈ T, ¬ ∀ x ∈ Dl m d, ∃ i, r i = x) * ∏ i, w (r i) =
      ∑ Q ∈ S.powerset, ∑ R ∈ T.powerset, (-1) ^ Q.card * (-1) ^ R.card * HB w (Fintype.card F) (DQ l Q ∪ DQ m R) := by
  simp_rw [← hitB, ie, sum_mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have e : (∀ x ∈ DQ l Q ∪ DQ m R, ∃ i, r i = x) ↔ (∀ d ∈ Q, ∀ x ∈ Dl l d, ∃ i, r i = x) ∧ ∀ d ∈ R, ∀ x ∈ Dl m d, ∃ i, r i = x := by
    simp only [DQ, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => ⟨fun d hd x hx => h x (Or.inl ⟨d, hd, hx⟩), fun d hd x hx => h x (Or.inr ⟨d, hd, hx⟩)⟩
    · rintro ⟨h1, h2⟩ x (⟨d, hd, hx⟩ | ⟨d, hd, hx⟩)
      exacts [h1 d hd x hx, h2 d hd x hx]
  rw [ind_iff e, ind_and]
  ring

/-- Four signed bases. -/
def bF (b : ℕ) (Y V : ℤ) (i j : ℕ) : ℤ := ((if i = 1 ∨ i = 3 then 0 else Y) + (if i = 2 ∨ i = 3 then 0 else V) + 6 - j) ^ b

theorem HB_eq {l m : Leaf} (h : l ≠ m) (Y V : ℤ) (b : ℕ) (B : Finset Leaf) : HB (w2 l m Y V) b B = ∑ j ∈ range 7, (((B.erase l).erase m).card.choose j * (-1) ^ j : ℤ) *
    (bF b Y V 0 j - (if l ∈ B then bF b Y V 1 j else 0) - (if m ∈ B then bF b Y V 2 j else 0) + if l ∈ B ∧ m ∈ B then bF b Y V 3 j else 0) := by
  set C := (B.erase l).erase m with hC
  have lC : l ∉ C := fun h' => notMem_erase l B (mem_of_mem_erase h')
  have mC : m ∉ C := notMem_erase m _
  have cC : C.card ≤ 6 := by
    have : C ⊆ (univ.erase l).erase m := erase_subset_erase _ (erase_subset_erase _ (subset_univ _))
    have := card_le_card this
    rwa [card_erase_of_mem (mem_erase.mpr ⟨h.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
  have pw : ∀ f : ℕ → ℤ, ∑ A ∈ C.powerset, (-1) ^ A.card * f A.card = ∑ j ∈ range 7, (C.card.choose j * (-1) ^ j) * f j := fun f => by
    have := sum_powerset_apply_card (fun j => (-1 : ℤ) ^ j * f j) (x := C)
    simp only [nsmul_eq_mul] at this
    rw [this]
    refine (sum_subset (range_subset_range.mpr (by omega)) fun j _ hj => by
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj; omega)]; simp).trans (sum_congr rfl fun j _ => by ring)
  have sw : ∀ A : Finset Leaf, (∑ x, if x ∈ A then 0 else w2 l m Y V x) = (if l ∈ A then 0 else Y) + (if m ∈ A then 0 else V) + 6 - ((A.erase l).erase m).card := fun A => by
    have hm : m ∈ univ.erase l := mem_erase.mpr ⟨h.symm, mem_univ _⟩
    rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase _ _ hm]
    have e : ∀ x ∈ (univ.erase l).erase m, (if x ∈ A then 0 else w2 l m Y V x) = 1 - if x ∈ A then 1 else 0 := fun x hx => by
      simp only [mem_erase, mem_univ, and_true] at hx
      unfold w2
      rw [if_neg hx.1, if_neg hx.2]; split_ifs <;> simp
    rw [sum_congr rfl e, sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_erase_of_mem hm, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have e2 : ((univ.erase l).erase m).filter (· ∈ A) = (A.erase l).erase m := by ext x; simp [and_assoc]
    rw [e2]
    unfold w2
    simp only [if_true, if_neg h, if_neg h.symm, nsmul_eq_mul, mul_one, one_mul]
    push_cast; ring
  have k0 : ∀ A ∈ C.powerset, l ∉ A ∧ m ∉ A := fun A hA => ⟨fun h' => lC (mem_powerset.mp hA h'), fun h' => mC (mem_powerset.mp hA h')⟩
  -- the four parts
  have p0 : ∑ A ∈ C.powerset, (-1 : ℤ) ^ A.card * (∑ x, if x ∈ A then 0 else w2 l m Y V x) ^ b = ∑ j ∈ range 7, (C.card.choose j * (-1) ^ j : ℤ) * bF b Y V 0 j := by
    rw [← pw]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨h1, h2⟩ := k0 A hA
    rw [sw, if_neg h1, if_neg h2, erase_eq_of_notMem h1, erase_eq_of_notMem h2]; simp [bF]
  have p1 : ∑ A ∈ C.powerset, (-1 : ℤ) ^ (insert l A).card * (∑ x, if x ∈ insert l A then 0 else w2 l m Y V x) ^ b = - ∑ j ∈ range 7, (C.card.choose j * (-1) ^ j : ℤ) * bF b Y V 1 j := by
    rw [← pw, ← sum_neg_distrib]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨h1, h2⟩ := k0 A hA
    rw [sw, if_pos (mem_insert_self _ _), if_neg (by simp [h2, h.symm]), erase_insert h1, erase_eq_of_notMem h2, card_insert_of_notMem h1, pow_succ]; simp [bF]
  have p2 : ∑ A ∈ C.powerset, (-1 : ℤ) ^ (insert m A).card * (∑ x, if x ∈ insert m A then 0 else w2 l m Y V x) ^ b = - ∑ j ∈ range 7, (C.card.choose j * (-1) ^ j : ℤ) * bF b Y V 2 j := by
    rw [← pw, ← sum_neg_distrib]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨h1, h2⟩ := k0 A hA
    rw [sw, if_pos (mem_insert_self _ _), if_neg (by simp [h1, h]), erase_eq_of_notMem (a := l) (by simp [h1, h]), erase_insert h2, card_insert_of_notMem h2, pow_succ]; simp [bF]
  have p3 : ∑ A ∈ C.powerset, (-1 : ℤ) ^ (insert l (insert m A)).card * (∑ x, if x ∈ insert l (insert m A) then 0 else w2 l m Y V x) ^ b =
      ∑ j ∈ range 7, (C.card.choose j * (-1) ^ j : ℤ) * bF b Y V 3 j := by
    rw [← pw]
    refine sum_congr rfl fun A hA => ?_
    obtain ⟨h1, h2⟩ := k0 A hA
    have h3 : l ∉ insert m A := by simp [h1, h]
    rw [sw, if_pos (mem_insert_self _ _), if_pos (by simp), erase_insert h3, erase_insert h2, card_insert_of_notMem h3, card_insert_of_notMem h2, pow_succ, pow_succ]; simp [bF]
  unfold HB
  by_cases hl : l ∈ B <;> by_cases hm : m ∈ B
  · have e : B = insert l (insert m C) := by
      rw [hC, insert_erase (mem_erase.mpr ⟨h.symm, hm⟩), insert_erase hl]
    have h3 : l ∉ insert m C := by simp [lC, h]
    rw [show ∀ f : Finset Leaf → ℤ, ∑ A ∈ B.powerset, f A = ∑ A ∈ (insert l (insert m C)).powerset, f A from fun f => by rw [← e],
      sum_powerset_insert h3, sum_powerset_insert mC, sum_powerset_insert mC, p0, p1, p2, p3]
    simp only [hl, hm, and_self, if_true, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]; ring
  · have e : B = insert l C := by rw [hC, erase_eq_of_notMem (by simp [hm]), insert_erase hl]
    rw [show ∀ f : Finset Leaf → ℤ, ∑ A ∈ B.powerset, f A = ∑ A ∈ (insert l C).powerset, f A from fun f => by rw [← e], sum_powerset_insert lC, p0, p1]
    simp only [hl, hm, and_false, if_true, if_false, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]; simp; ring
  · have e : B = insert m C := by rw [hC, erase_eq_of_notMem hl, insert_erase hm]
    rw [show ∀ f : Finset Leaf → ℤ, ∑ A ∈ B.powerset, f A = ∑ A ∈ (insert m C).powerset, f A from fun f => by rw [← e], sum_powerset_insert mC, p0, p2]
    simp only [hl, hm, false_and, if_true, if_false, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]; simp; ring
  · have e : B = C := by rw [hC, erase_eq_of_notMem hl, erase_eq_of_notMem hm]
    rw [show ∀ f : Finset Leaf → ℤ, ∑ A ∈ B.powerset, f A = ∑ A ∈ C.powerset, f A from fun f => by rw [← e], p0]
    simp [hl, hm]
end
end P512S
