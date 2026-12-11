import ShrincsGolfCandidate.S2795.PairR0Cell
/-! Round 0: own signatures against the local tables, cell counts of the relations. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g : ℕ}

theorem nc_lf {cl : Own1 n → Fin 8} {u : Fin n} {j : Fin 8} {Q : Finset L16} (h : ∀ x, cl (u, x) = j ↔ x ∈ Q) {S : Finset I} {P : I → Own1 n} (hP : ∀ i ∈ S, P i ∈ Wc u) :
    nc cl S P j = hs univ Q (lf S P) := by
  have := card_in S fun i => (P i).2 ∈ Q
  unfold nc hs lf
  rw [this]
  congr 1
  refine filter_congr fun i hi => ?_
  have e : P i = (u, (P i).2) := Prod.ext (mem_filter.mp (hP i hi)).2 rfl
  rw [← h, ← e]; simp [fib]
theorem pr_lf {cl : Own1 n → Fin 8} {u : Fin n} {w8 : Fin 8 → ℚ} {w : L16 → ℚ} {l : L16} (h : ∀ x, w8 (cl (u, x)) = w (dx l x)) {S : Finset I} {P : I → Own1 n} (hP : ∀ i ∈ S, P i ∈ Wc u) :
    ∏ i ∈ S, w8 (cl (P i)) = ∏ i, w (dx l (lf S P i)) := by
  rw [← prod_coe_sort S fun i => w8 (cl (P i))]
  refine prod_congr rfl fun i _ => ?_
  rw [← h]
  have e : P i.val = (u, lf S P i) := Prod.ext (mem_filter.mp (hP i.val i.2)).2 rfl
  rw [← e]

/-- One group. -/
theorem own1J [NeZero n] {cl : Own1 n → Fin 8} {u : Fin n} {l : L16} {Q : Finset L16} (h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16)) (h1 : ∀ x, cl (u, x) = 1 ↔ x ∈ Q)
    {w8 : Fin 8 → ℚ} {w : L16 → ℚ} (hw : ∀ x, w8 (cl (u, x)) = w (dx l x)) (S : Finset I) (c : (S → L16) → ℚ) (k : ℕ × ℕ) :
    umean (I → Own1 n) (fun P => if (nc cl S P 0, nc cl S P 1) = k then inC (Wc u) S P * c (lf S P) * ∏ i ∈ S, w8 (cl (P i)) else 0) =
      (1 / n) ^ S.card * umean (S → L16) fun r => if (hs univ {l} r, hs univ Q r) = k then c r * ∏ i, w (dx l (r i)) else 0 := by
  rw [← ownE u S]
  refine umean_congr fun P => ?_
  rw [inC_eq]
  by_cases hP : ∀ i ∈ S, P i ∈ Wc u
  · rw [if_pos hP, nc_lf h0 hP, nc_lf h1 hP, pr_lf hw hP, one_mul, one_mul]
  · simp [if_neg hP]

/-- Two groups. -/
theorem own2J [NeZero n] {q : ℕ} {cl : Own1 n → Fin 8} {u u' : Fin n} {l m : L16} (h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16)) (h1 : ∀ x, cl (u, x) ≠ 1)
    (h0' : ∀ x, cl (u', x) ≠ 0) (h1' : ∀ x, cl (u', x) = 1 ↔ x ∈ ({m} : Finset L16)) {w8 : Fin 8 → ℚ} {w : L16 → ℚ} (w0 : ∀ j, 0 ≤ w8 j) (hw : ∀ x, w8 (cl (u, x)) = w (dx l x))
    (hw' : ∀ x, w8 (cl (u', x)) = w (dx m x)) {K : Tb3} (hK : T1OK q w K) {S S' : Finset I} (d : Disjoint S S') (hq : S.card + S'.card ≤ q) (a b : Fin g) {k : ℕ × ℕ}
    (hk : k ∈ range (S.card + 1) ×ˢ range (S'.card + 1)) :
    umean (I → Own1 n) (fun P => if (nc cl (S ∪ S') P 0, nc cl (S ∪ S') P 1) = k then
      inC (Wc u) S P * inC (Wc u') S' P * (q1 a l (lf S P) * q1 b m (lf S' P)) * ∏ i ∈ S ∪ S', w8 (cl (P i)) else 0) ≤
      (1 / n) ^ (S.card + S'.card) * (Lg g K S.card k.1 * Lg g K S'.card k.2) := by
  obtain ⟨k1, k2⟩ := mem_product.mp hk
  rw [mem_range] at k1 k2
  let f : (I → Own1 n) → ℚ := fun P => inC (Wc u) S P * if hs univ {l} (lf S P) = k.1 then q1 a l (lf S P) * ∏ i, w (dx l (lf S P i)) else 0
  let f' : (I → Own1 n) → ℚ := fun P => inC (Wc u') S' P * if hs univ {m} (lf S' P) = k.2 then q1 b m (lf S' P) * ∏ i, w (dx m (lf S' P i)) else 0
  have fd : Dep S f := fun P P' h => by simp only [f, inC_dep _ S P P' h, lf_dep S P P' h]
  have fd' : Dep S' f' := fun P P' h => by simp only [f', inC_dep _ S' P P' h, lf_dep S' P P' h]
  have e : ∀ P, (if (nc cl (S ∪ S') P 0, nc cl (S ∪ S') P 1) = k then inC (Wc u) S P * inC (Wc u') S' P * (q1 a l (lf S P) * q1 b m (lf S' P)) * ∏ i ∈ S ∪ S', w8 (cl (P i)) else 0) = f P * f' P := fun P => by
    simp only [f, f']
    rw [inC_eq, inC_eq]
    by_cases hP : ∀ i ∈ S, P i ∈ Wc u
    · by_cases hP' : ∀ i ∈ S', P i ∈ Wc u'
      · have un : ∀ j, nc cl (S ∪ S') P j = nc cl S P j + nc cl S' P j := fun j => hs_union d _ P
        have emp : ∀ x : L16, False ↔ x ∈ (∅ : Finset L16) := fun x => by simp
        rw [if_pos hP, if_pos hP', un, un, nc_lf h0 hP, nc_lf h1' hP', nc_lf (j := 1) (Q := ∅) (fun x => by simp [h1 x]) hP, nc_lf (j := 0) (Q := ∅) (fun x => by simp [h0' x]) hP',
          hs_empty, hs_empty, add_zero, zero_add, prod_union d, pr_lf hw hP, pr_lf hw' hP']
        by_cases e1 : hs univ {l} (lf S P) = k.1
        · by_cases e2 : hs univ {m} (lf S' P) = k.2
          · rw [if_pos (Prod.ext e1 e2), if_pos e1, if_pos e2]; ring
          · rw [if_neg (fun h => e2 (congrArg Prod.snd h)), if_neg e2]; ring
        · rw [if_neg (fun h => e1 (congrArg Prod.fst h)), if_neg e1]; ring
      · simp [if_neg hP']
    · simp [if_neg hP]
  rw [umean_congr e, indep fd fd' d]
  have W : ∀ (S : Finset I) (r : S → L16) (l : L16) (u : Fin n), (∀ x, w8 (cl (u, x)) = w (dx l x)) → 0 ≤ ∏ i, w (dx l (r i)) := fun S r l u h => prod_nonneg fun i _ => by rw [← h]; exact w0 _
  have g1 : umean (I → Own1 n) f = _ := ownE u S fun r => if hs univ {l} r = k.1 then q1 a l r * ∏ i, w (dx l (r i)) else 0
  have g2 : umean (I → Own1 n) f' = _ := ownE u' S' fun r => if hs univ {m} r = k.2 then q1 b m r * ∏ i, w (dx m (r i)) else 0
  have c1 := Fintype.card_coe S
  have c2 := Fintype.card_coe S'
  have l1 := law1 (Z := S) hK a l (x := k.1) (by omega) (by omega)
  have l2 := law1 (Z := S') hK b m (x := k.2) (by omega) (by omega)
  rw [c1] at l1
  rw [c2] at l2
  have n2 : 0 ≤ umean (S' → L16) fun r => if hs univ {m} r = k.2 then q1 b m r * ∏ i, w (dx m (r i)) else 0 := umean_nonneg fun r => by
    split_ifs
    · exact mul_nonneg (q1_nonneg _ _ _) (W S' r m u' hw')
    · exact le_rfl
  have n1 : 0 ≤ umean (S → L16) fun r => if hs univ {l} r = k.1 then q1 a l r * ∏ i, w (dx l (r i)) else 0 := umean_nonneg fun r => by
    split_ifs
    · exact mul_nonneg (q1_nonneg _ _ _) (W S r l u hw)
    · exact le_rfl
  rw [g1, g2, pow_add, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul l1 l2 n2 (n1.trans l1)) (by positivity)

/-! ### Leaves relative to `l` -/
theorem dx0 : ∀ l x : L16, dx l x = 0 ↔ x = l := by decide
theorem dxe : ∀ l m x : L16, dx l x = dx l m ↔ x = m := by decide +kernel
theorem dx4 : ∀ l x : L16, (dx l x).val % 4 = 0 ↔ x.val % 4 = l.val % 4 := by decide
theorem dx4e : ∀ l m x : L16, (dx l x).val % 4 = (dx l m).val % 4 ↔ x.val % 4 = m.val % 4 := by decide +kernel
theorem wt_dx (l m x : L16) (ke τ ν : ℚ) : wt (dx l m) ke τ ν (dx l x) = if x = l then 1 else if x = m then ke else if x.val % 4 = l.val % 4 ∨ x.val % 4 = m.val % 4 then τ else ν := by
  unfold wt; simp only [dx0, dxe, dx4, dx4e]
theorem wt0_dx (l x : L16) (τ : ℚ) : wt 0 1 τ 1 (dx l x) = if x = l then 1 else if x.val % 4 = l.val % 4 then τ else 1 := by
  have := wt_dx l l x 1 τ 1
  rw [(dx0 l l).mpr rfl] at this
  rw [this]; split_ifs <;> simp_all

/-! ### Cells of the relations -/
theorem cnt_tt : ∀ l m : L16, l ≠ m → ∀ j, (univ.filter fun x => ca true true l m x = j).card = if l.val % 4 = m.val % 4 then ![0, 0, 1, 1, 2, 0, 0, 12] j else ![0, 0, 1, 1, 0, 3, 3, 8] j := by decide +kernel
theorem cnt_ff : ∀ l m : L16, ∀ j, (univ.filter fun x => ca false false l m x = j).card = if l.val % 4 = m.val % 4 then ![0, 0, 0, 0, 4, 0, 0, 12] j else ![0, 0, 0, 0, 0, 4, 4, 8] j := by decide +kernel
theorem cnt_tf : ∀ l m : L16, ∀ j, (univ.filter fun x => ca true false l m x = j).card = if l.val % 4 = m.val % 4 then ![0, 0, 1, 0, 3, 0, 0, 12] j else ![0, 0, 1, 0, 0, 3, 4, 8] j := by decide +kernel
theorem cnt_ft : ∀ l m : L16, ∀ j, (univ.filter fun x => ca false true l m x = j).card = if l.val % 4 = m.val % 4 then ![0, 0, 0, 1, 3, 0, 0, 12] j else ![0, 0, 0, 1, 0, 4, 3, 8] j := by decide +kernel
theorem cnt_m : ∀ l : L16, ∀ j, (univ.filter fun x => cm true l x = j).card = ![0, 0, 1, 0, 0, 3, 0, 12] j ∧ (univ.filter fun x => cm false l x = j).card = ![0, 0, 0, 0, 0, 4, 0, 12] j := by decide +kernel

/-- Cells outside the groups `u`, `u'`. -/
def Ec (u u' : Fin n) : Finset (Own1 n) := (Wc u ∪ Wc u')ᶜ
theorem mem_Ec (u u' : Fin n) (c : Own1 n) : c ∈ Ec u u' ↔ c.1 ∈ univ \ {u, u'} := by simp [Ec, Wc]

/-- The cell counts of the relation are those of `C`. -/
def CelOK (go : ℕ) (C : Cel) (t t' : Own1 (go * 2)) : Prop :=
  ((fib (clF t t') 2 ∩ Ec t.1 t'.1).card : ℚ) = C.b ∧ ((fib (clF t t') 3 ∩ Ec t.1 t'.1).card : ℚ) = C.b ∧ ((fib (clF t t') 4 ∩ Ec t.1 t'.1).card : ℚ) = C.c (dx t.2 t'.2) ∧
  ((fib (clF t t') 5 ∩ Ec t.1 t'.1).card : ℚ) = C.d (dx t.2 t'.2) ∧ ((fib (clF t t') 6 ∩ Ec t.1 t'.1).card : ℚ) = C.d (dx t.2 t'.2) ∧
  ((fib (clF t t') 7 ∩ Ec t.1 t'.1).card : ℚ) = C.o go (dx t.2 t'.2) ∧ 0 < C.o go (dx t.2 t'.2)

theorem celF {go : ℕ} (t t' : Own1 (go * 2)) (j : Fin 8) : (fib (clF t t') j ∩ Ec t.1 t'.1).card =
    (go - if t.1 = t'.1 then 1 else if t'.1.val % 2 = t.1.val % 2 then 2 else 1) * (univ.filter fun x => ca true (decide (t'.1.val % 2 = t.1.val % 2)) t.2 t'.2 x = j).card +
    (go - if t'.1.val % 2 = t.1.val % 2 then 0 else 1) * (univ.filter fun x => ca false (decide (¬ t'.1.val % 2 = t.1.val % 2)) t.2 t'.2 x = j).card := by
  rw [cellE (clF t t') (Ec t.1 t'.1) (univ \ {t.1, t'.1}) (mem_Ec _ _) t.1 (fun s x => ca s (decide ((s = true) ↔ t'.1.val % 2 = t.1.val % 2)) t.2 t'.2 x) ?_ j, (parV t.1 t'.1).1, (parV t.1 t'.1).2]
  · simp
  · intro c hc
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
    rw [clF, if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
    congr 1
    simp only [decide_eq_true_eq, decide_eq_decide]
    omega

theorem celS_ok {go : ℕ} (h2 : 2 ≤ go) (u : Fin (go * 2)) {l m : L16} (h : l ≠ m) : CelOK go (celS go) (u, l) (u, m) := by
  have c : (2 : ℚ) ≤ go := by exact_mod_cast h2
  have v : ∀ j, ((fib (clF (u, l) (u, m)) j ∩ Ec u u).card : ℚ) = _ := fun j => congrArg Nat.cast (celF (u, l) (u, m) j)
  simp only [decide_true, not_true_eq_false, decide_false, if_true, cnt_tt l m h, cnt_ff, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ go by omega), Nat.sub_zero] at v
  unfold CelOK
  simp only [celS, Cel.c, Cel.d, Cel.o, dx4, v, eq_comm (a := m.val % 4)]
  by_cases e : l.val % 4 = m.val % 4
  · simp only [e, if_true, if_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> first | ring1 | linarith
  · simp only [e, if_true, if_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> first | ring1 | linarith
theorem celP_ok {go : ℕ} (h2 : 2 ≤ go) {u u' : Fin (go * 2)} (hu : u ≠ u') (hp : u'.val % 2 = u.val % 2) {l m : L16} (h : l ≠ m) : CelOK go (celP go) (u, l) (u', m) := by
  have c : (2 : ℚ) ≤ go := by exact_mod_cast h2
  have v : ∀ j, ((fib (clF (u, l) (u', m)) j ∩ Ec u u').card : ℚ) = _ := fun j => congrArg Nat.cast (celF (u, l) (u', m) j)
  simp only [hp, if_neg hu, decide_true, not_true_eq_false, decide_false, if_true, cnt_tt l m h, cnt_ff, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2, Nat.sub_zero] at v
  unfold CelOK
  simp only [celP, Cel.c, Cel.d, Cel.o, dx4, v, eq_comm (a := m.val % 4)]
  by_cases e : l.val % 4 = m.val % 4
  · simp only [e, if_true, if_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> first | ring1 | linarith
  · simp only [e, if_true, if_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> first | ring1 | linarith
theorem celQ_ok {go : ℕ} (h2 : 2 ≤ go) {u u' : Fin (go * 2)} (hp : ¬ u'.val % 2 = u.val % 2) (l m : L16) : CelOK go (celQ go) (u, l) (u', m) := by
  have c : (2 : ℚ) ≤ go := by exact_mod_cast h2
  have hu : u ≠ u' := fun h => hp (by rw [h])
  have v : ∀ j, ((fib (clF (u, l) (u', m)) j ∩ Ec u u').card : ℚ) = _ := fun j => congrArg Nat.cast (celF (u, l) (u', m) j)
  simp only [hp, if_neg hu, not_false_eq_true, decide_true, decide_false, if_false, cnt_tf, cnt_ft, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ go by omega), Nat.cast_one] at v
  unfold CelOK
  simp only [celQ, Cel.c, Cel.d, Cel.o, dx4, v, eq_comm (a := m.val % 4)]
  by_cases e : l.val % 4 = m.val % 4
  · simp only [e, if_true, if_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> first | ring1 | linarith
  · simp only [e, if_true, if_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> first | ring1 | linarith
end P512S
