import ShrincsGolfCandidate.S2795.MeanCap
import ShrincsGolfCandidate.S2795.MeanDig
import ShrincsGolfCandidate.S2795.MeanProg
set_option debug.skipKernelTC true

/-! # The kernel program bounds the chain (`MeanSound.lean`) -/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset Polynomial

theorem fn_eq {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := rfl
theorem mask_eq (w : ℕ) : mask w = 2 ^ w - 1 := rfl
theorem sl_eq (W P i : ℕ) : sl W P i = dg (2 ^ W) P i := by
  change (P >>> (W * i)) &&& (2 ^ W - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
theorem all_eq {n : ℕ} {p : ℕ → Bool} : all n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    have e : all (n + 1) p = cond (p n) (all n p) false := rfl
    rw [e]
    cases h : p n
    · simp only [cond_false, Bool.false_eq_true, false_iff]; exact fun h' => by simpa [h] using h' n n.lt_succ_self
    · rw [cond_true, ih]
      exact ⟨fun h' i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h' i) fun e => e ▸ h, fun h' i hi => h' i (by omega)⟩

/-! ### Chains -/

/-- One more signature, on integers. -/
def Opn (c b e : ℕ) (v : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun x j k => c * v x j k + b * v x (j + 1) k + e * v x j (k + 1)

theorem Op_cast (c b e : ℕ) (d D : ℚ) (hd : d ≠ 0) (f : ℕ → ℕ → ℕ → ℕ) :
    Op (c / d) (b / d) (e / d) (fun x j k => (f x j k : ℚ) / D) = fun x j k => (Opn c b e f x j k : ℚ) / (d * D) := by
  funext x j k; unfold Op Opn; push_cast
  by_cases hD : D = 0
  · simp [hD]
  · field_simp

theorem Op_iter (c b e : ℕ) (d : ℚ) (hd : d ≠ 0) (n : ℕ) (D : ℚ) (f : ℕ → ℕ → ℕ → ℕ) :
    (Op (c / d) (b / d) (e / d))^[n] (fun x j k => (f x j k : ℚ) / D) = fun x j k => ((Opn c b e)^[n] f x j k : ℚ) / (d ^ n * D) := by
  induction n generalizing D f with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, Op_cast _ _ _ _ _ hd, ih, Function.iterate_succ_apply]; funext x j k; rw [pow_succ, mul_assoc]

section chain
variable {W c t D : ℕ} {G R : ℕ → ℕ}

/-- Value at owner load `x`, `l` other group members, `k` low-bit signatures. -/
def stv (W : ℕ) (G R : ℕ → ℕ) (x l k : ℕ) : ℕ := if x < 8 then dg (2 ^ W) (G k) (x + 8 * l) else dg (2 ^ W) (R k) (x - 8 + l)

theorem Ec_dg (hW : 1 < 2 ^ W) (ht : 1 ≤ t) (n : ℕ) (V : ℕ → ℕ) (hV : ∀ k i, dg (2 ^ W) (V k) i ≤ D) : ∀ h, D * (c + t) ^ h < 2 ^ W →
    (∀ k i, dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V h k) i ≤ D * (c + t) ^ h) ∧ ∀ h' < h, ∀ k i,
      dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V (h' + 1) k) i = c * dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V h' k) i +
        1 * dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V h' k) (i + n) + (t - 1) * dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V h' (k + 1)) i
  | 0, _ => ⟨fun k i => by rw [pow_zero, mul_one]; exact hV k i, fun h' hh => absurd hh (Nat.not_lt_zero _)⟩
  | h + 1, hb => by
    have hle : D * (c + t) ^ h ≤ D * (c + t) ^ (h + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h.le_succ)
    obtain ⟨i1, i2⟩ := Ec_dg hW ht n V hV h (hle.trans_lt hb)
    set f := Ec c (Nat.pred t) (Nat.mul W n) V h with hf
    have e : ∀ k, Ec c (Nat.pred t) (Nat.mul W n) V (h + 1) k = 1 * (c * f k + 1 * (f k / (2 ^ W) ^ n)) + (t - 1) * f (k + 1) := fun k => by
      change c * f k + (f k >>> (W * n)) + (t - 1) * f (k + 1) = _
      rw [Nat.shiftRight_eq_div_pow, pow_mul, one_mul, one_mul]
    have b1 : ∀ k i, c * dg (2 ^ W) (f k) i + 1 * dg (2 ^ W) (f k) (i + n) + (t - 1) * dg (2 ^ W) (f (k + 1)) i ≤ D * (c + t) ^ (h + 1) := fun k i => by
      have a1 := Nat.mul_le_mul_left c (i1 k i)
      have a2 := i1 k (i + n)
      have a3 := Nat.mul_le_mul_left (t - 1) (i1 (k + 1) i)
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_sub_cancel_left] at a3 ⊢
      calc _ ≤ c * (D * (c + (1 + u)) ^ h) + 1 * (D * (c + (1 + u)) ^ h) + u * (D * (c + (1 + u)) ^ h) := by omega
        _ = _ := by ring
    have s1 : ∀ k i, dg (2 ^ W) (c * f k + 1 * (f k / (2 ^ W) ^ n)) i = c * dg (2 ^ W) (f k) i + 1 * dg (2 ^ W) (f k) (i + n) := fun k i => by
      rw [dg_lin hW, dg_shift]
      intro j; rw [dg_shift]; exact ((Nat.le_add_right _ _).trans (b1 k j)).trans_lt hb
    have s2 : ∀ k i, dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W n) V (h + 1) k) i =
        c * dg (2 ^ W) (f k) i + 1 * dg (2 ^ W) (f k) (i + n) + (t - 1) * dg (2 ^ W) (f (k + 1)) i := fun k i => by
      rw [e, dg_lin hW, s1, one_mul (_ + _)]
      intro j; rw [s1, one_mul (_ + _)]; exact (b1 k j).trans_lt hb
    refine ⟨fun k i => (s2 k i).trans_le (b1 k i), fun h' hh => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with h1 | rfl
    · exact i2 h' h1
    · exact s2

theorem Oc_dg (hW : 1 < 2 ^ W) (hc : 1 ≤ c + t) (V : ℕ → ℕ) (hV : ∀ k i, dg (2 ^ W) (V k) i ≤ D) : ∀ o, D * (c + t) ^ o < 2 ^ W →
    (∀ k i, dg (2 ^ W) (Oc c t V o k) i ≤ D * (c + t) ^ o) ∧ ∀ o' < o, ∀ k i,
      dg (2 ^ W) (Oc c t V (o' + 1) k) i = c * dg (2 ^ W) (Oc c t V o' k) i + t * dg (2 ^ W) (Oc c t V o' (k + 1)) i
  | 0, _ => ⟨fun k i => by rw [pow_zero, mul_one]; exact hV k i, fun h' hh => absurd hh (Nat.not_lt_zero _)⟩
  | o + 1, hb => by
    have hle : D * (c + t) ^ o ≤ D * (c + t) ^ (o + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc o.le_succ)
    obtain ⟨i1, i2⟩ := Oc_dg hW hc V hV o (hle.trans_lt hb)
    have b1 : ∀ k i, c * dg (2 ^ W) (Oc c t V o k) i + t * dg (2 ^ W) (Oc c t V o (k + 1)) i ≤ D * (c + t) ^ (o + 1) := fun k i => by
      have a1 := Nat.mul_le_mul_left c (i1 k i)
      have a3 := Nat.mul_le_mul_left t (i1 (k + 1) i)
      calc _ ≤ c * (D * (c + t) ^ o) + t * (D * (c + t) ^ o) := by omega
        _ = _ := by ring
    have s2 : ∀ k i, dg (2 ^ W) (Oc c t V (o + 1) k) i = c * dg (2 ^ W) (Oc c t V o k) i + t * dg (2 ^ W) (Oc c t V o (k + 1)) i := fun k i =>
      dg_lin hW c t _ _ (fun j => (b1 k j).trans_lt hb) i
    refine ⟨fun k i => (s2 k i).trans_le (b1 k i), fun h' hh => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hh with h1 | rfl
    · exact i2 h' h1
    · exact s2

theorem tv_dg (hW : 1 < 2 ^ W) (P Q i : ℕ) : dg (2 ^ W) (tv W P Q) i = if i < 8 then dg (2 ^ W) P i else dg (2 ^ W) Q (i - 8) := by
  rw [← dg_join hW]
  change dg _ ((P &&& (2 ^ (W * 8) - 1)) + Q <<< (W * 8)) i = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, pow_mul]

/-- **Slots of `Uu`.** -/
theorem Uu_dg (hW : 1 < 2 ^ W) (ht : 1 ≤ t) (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ D) (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ D) {h o : ℕ}
    (hb : D * (c + t) ^ (h + o) < 2 ^ W) (k x : ℕ) : dg (2 ^ W) (Uu W c t G R h o k) x = (Opn c 0 t)^[o] ((Opn c 1 (t - 1))^[h] (stv W G R)) x 0 k ∧
      dg (2 ^ W) (Uu W c t G R h o k) x ≤ D * (c + t) ^ (h + o) := by
  have hbh : D * (c + t) ^ h < 2 ^ W := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))).trans_lt hb
  obtain ⟨g1, g2⟩ := Ec_dg (c := c) hW ht 8 G hG h hbh
  obtain ⟨r1, r2⟩ := Ec_dg (c := c) hW ht 1 R hR h hbh
  rw [show Nat.mul W 1 = W from Nat.mul_one W] at r1 r2
  have key : ∀ h' ≤ h, ∀ x l k, (Opn c 1 (t - 1))^[h'] (stv W G R) x l k = if x < 8 then dg (2 ^ W) (Ec c (Nat.pred t) (Nat.mul W 8) G h' k) (x + 8 * l)
      else dg (2 ^ W) (Ec c (Nat.pred t) W R h' k) (x - 8 + l) := by
    intro h'
    induction h' with
    | zero => intro _ x l k; rfl
    | succ n ih =>
      intro hn x l k
      have ih := ih (by omega)
      rw [Function.iterate_succ_apply', Opn, ih, ih, ih]
      split_ifs
      · rw [g2 n (by omega), mul_add, ← add_assoc]
      · rw [r2 n (by omega), ← add_assoc]
  set V : ℕ → ℕ := fun k => tv W (Ec c (Nat.pred t) (Nat.mul W 8) G h k) (Ec c (Nat.pred t) W R h k) with hV
  have vd : ∀ k i, dg (2 ^ W) (V k) i = (Opn c 1 (t - 1))^[h] (stv W G R) i 0 k := fun k i => by
    rw [key h le_rfl, hV, tv_dg hW]; simp only [mul_zero, add_zero]
  have vb : ∀ k i, dg (2 ^ W) (V k) i ≤ D * (c + t) ^ h := fun k i => by
    rw [hV, tv_dg hW]; split_ifs; exacts [g1 _ _, r1 _ _]
  obtain ⟨o1, o2⟩ := Oc_dg (c := c) (t := t) hW (by omega) V vb o (by rwa [mul_assoc, ← pow_add])
  refine ⟨?_, (o1 k x).trans_eq (by rw [mul_assoc, ← pow_add])⟩
  have : ∀ o' ≤ o, ∀ x k, dg (2 ^ W) (Oc c t V o' k) x = (Opn c 0 t)^[o'] ((Opn c 1 (t - 1))^[h] (stv W G R)) x 0 k := by
    intro o'
    induction o' with
    | zero => intro _ x k; exact vd k x
    | succ n ih =>
      intro hn x k
      have ih := ih (by omega)
      rw [Function.iterate_succ_apply', Opn, ← ih, ← ih, o2 n (by omega), zero_mul, add_zero]
  exact this o le_rfl x k
end chain

/-! ### Rows of the law table -/

noncomputable def rowP : List ℕ → ℕ[X]
  | [] => 0
  | a :: l => C a * X ^ l.length + rowP l

theorem horner_eq (W : ℕ) : ∀ (l : List ℕ) (r : ℕ), horner W l r = r * (2 ^ W) ^ l.length + (rowP l).eval (2 ^ W)
  | [], r => by simp [horner, rowP]
  | a :: l, r => by
    change horner W l ((r <<< W) + a) = _
    rw [horner_eq W l, Nat.shiftLeft_eq, rowP, eval_add, eval_mul, eval_C, eval_pow, eval_X, List.length_cons]; ring

theorem rowP_big : ∀ (l : List ℕ) (j : ℕ), l.length ≤ j → (rowP l).coeff j = 0
  | [], _, _ => by simp [rowP]
  | a :: l, j, h => by
    rw [List.length_cons] at h
    rw [rowP, coeff_add, rowP_big l j (by omega), coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
theorem rowP_coeff : ∀ (l : List ℕ) (x : ℕ), x < l.length → (rowP l).coeff (l.length - 1 - x) = l.getD x 0
  | a :: l, 0, _ => by
    rw [rowP, coeff_add, rowP_big l _ (by simp), coeff_C_mul, coeff_X_pow, if_pos (by simp)]; simp
  | a :: l, x + 1, h => by
    rw [List.length_cons] at h
    have e : (a :: l).length - 1 - (x + 1) = l.length - 1 - x := by rw [List.length_cons]; omega
    rw [e, rowP, coeff_add, rowP_coeff l x (by omega), coeff_C_mul, coeff_X_pow, if_neg (by omega)]; simp
theorem rowP_one : ∀ l : List ℕ, (rowP l).eval 1 = l.sum
  | [] => by simp [rowP]
  | a :: l => by simp [rowP, rowP_one l]

theorem dot_eq (W : ℕ) (U : ℕ → ℕ) : ∀ (l : List (List ℕ)) (e : ℕ), dot W U l e = ∑ i ∈ range l.length, (rowP (l.getD i [])).eval (2 ^ W) * U (e + i)
  | [], e => by simp [dot]
  | a :: l, e => by
    change horner W a 0 * U e + dot W U l (e + 1) = _
    rw [dot_eq W U l, horner_eq, List.length_cons, sum_range_succ', add_comm]
    simp [add_assoc, add_comm 1]

/-- Slot `s` of a sum of products. -/
theorem dot_dg {W s D : ℕ} (hW : 1 < 2 ^ W) (U : ℕ → ℕ) (hU : ∀ k i, dg (2 ^ W) (U k) i ≤ D) (l : List (List ℕ)) (hl : ∀ r ∈ l, r.length = s + 1)
    (hs : (l.map List.sum).sum * D < 2 ^ W) : dg (2 ^ W) (dot W U l 0) s = ∑ e ∈ range l.length, ∑ x ∈ range (s + 1), (l.getD e []).getD x 0 * dg (2 ^ W) (U e) x := by
  have len : ∀ e < l.length, (l.getD e []).length = s + 1 := fun e he => hl _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]; exact List.getElem_mem he)
  have e1 : dot W U l 0 = (∑ e ∈ range l.length, rowP (l.getD e []) * toP (2 ^ W) (U e)).eval (2 ^ W) := by
    rw [dot_eq, eval_finsetSum]; exact sum_congr rfl fun e _ => by rw [eval_mul, toP_eval hW, zero_add]
  have e2 : (l.map List.sum).sum = ∑ e ∈ range l.length, (l.getD e []).sum := by
    rw [← Fin.sum_univ_eq_sum_range (fun e => (l.getD e []).sum), ← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp
  rw [e1, dg_eval (by omega)]
  · rw [finsetSum_coeff]
    refine sum_congr rfl fun e he => ?_
    have le := len e (mem_range.mp he)
    rw [coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun x hx => ?_
    simp only [Prod.swap, toP_coeff hW]
    rw [← rowP_coeff _ x (by rw [le]; exact mem_range.mp hx), le, Nat.add_sub_cancel]
  · intro i
    refine lt_of_le_of_lt ?_ hs
    rw [finsetSum_coeff, e2, sum_mul]
    exact sum_le_sum fun e _ => (coeff_mul_le hW _ (hU e) i).trans_eq (by rw [rowP_one])

/-- Slot `s` of the capped product. -/
theorem cap_dg {W s c t D U : ℕ} (hW : 1 < 2 ^ W) (hU : ∀ i, dg (2 ^ W) U i ≤ D) (hb : (c + t) ^ s * D < 2 ^ W) :
    dg (2 ^ W) ((t + c * 2 ^ W) ^ s * U) s = ∑ x ∈ range (s + 1), s.choose x * t ^ x * c ^ (s - x) * dg (2 ^ W) U x := by
  set p : ℕ[X] := (C c * X + C t) ^ s with hp
  have e : (t + c * 2 ^ W) ^ s = p.eval (2 ^ W) := by simp [hp, add_comm]
  have e1 : p.eval 1 = (c + t) ^ s := by simp [hp]
  rw [e, dg_mul hW p U fun i => ((coeff_mul_le hW p hU i).trans_eq (by rw [e1])).trans_lt hb]
  refine sum_congr rfl fun x hx => ?_
  have hx : x ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hx)
  congr 1
  have e2 : p = ∑ m ∈ range (s + 1), C (c ^ m * t ^ (s - m) * s.choose m) * X ^ m := by
    rw [hp, add_pow]; refine sum_congr rfl fun m _ => ?_
    simp only [C_mul, C_pow, mul_pow]
    rw [← C_eq_natCast, Nat.cast_id]; ring
  rw [e2, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.mpr (by omega)), Nat.choose_symm hx, Nat.sub_sub_self hx]; ring

/-! ### One round -/

theorem okM_le {W w n q : ℕ} {G : ℕ → ℕ} (hw : w ≤ W) (hW : 1 < 2 ^ W) (h : okM W w n G q = true) {k : ℕ} (hk : k ≤ q) (i : ℕ) :
    dg (2 ^ W) (G k) i ≤ 2 ^ w - 1 := by
  have h := Nat.eq_of_beq_eq_true (all_eq.mp h k (Nat.lt_succ_of_le hk))
  change G k &&& (2 ^ w - 1) * (((2 ^ W) ^ n - 1) / (2 ^ W - 1)) = G k at h
  rw [← Nat.geomSum_eq hW] at h
  have hl : 2 ^ w - 1 < 2 ^ W := by have := Nat.pow_le_pow_right (n := 2) (by norm_num) hw; have := Nat.one_le_two_pow (n := w); omega
  have e := dg_sum (B := 2 ^ W) (by omega) (fun _ => 2 ^ w - 1) (fun _ => hl) n i
  rw [← mul_sum] at e
  rw [← h]
  unfold dg at e ⊢
  rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow, pow_mul, e]
  refine Nat.and_le_right.trans ?_
  split_ifs <;> omega

/-- Row of the law table for `s` signatures in owner and group: at least the chances `p`, not much more than 1 in total. -/
structure RowOk (M s : ℕ) (p : ℕ → ℕ → ℚ) (l : List (List ℕ)) : Prop where
  len : ∀ r ∈ l, r.length = s + 1
  sum : (l.map List.sum).sum ≤ 2 ^ (M + 1)
  le : ∀ x ≤ s, ∀ e ≤ s, p x e ≤ ((l.getD e []).getD x 0 : ℕ) / 2 ^ M

theorem hb_le : ∀ r < 14, 1 ≤ hb r ∧ hb r ≤ 2 ^ roundL r ∧ roundL r ≤ 4 := by decide

/-- `Tq` is read off the slots of `Uu`. -/
theorem Tq_eq {W E D r h o : ℕ} {G R : ℕ → ℕ} (hr : r < 14) (hW : 1 < 2 ^ W) (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ D) (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ D)
    (hb' : D * (2 ^ roundL r) ^ (h + o) < 2 ^ W) (x k : ℕ) :
    Tq r h o (fun x l k => (stv W G R x l k : ℚ) / 2 ^ E) x 0 k =
      (dg (2 ^ W) (Uu W (2 ^ roundL r - hb r) (hb r) G R h o k) x : ℚ) / ((2 ^ roundL r) ^ (h + o) * 2 ^ E) := by
  obtain ⟨c21, c22, c23, c31, c32, c33, -⟩ := cards r hr
  obtain ⟨h1, h2, -⟩ := hb_le r hr
  have d0 : (2 : ℚ) ^ roundL r ≠ 0 := by positivity
  rw [(Uu_dg (D := D) hW h1 hG hR (by rwa [Nat.sub_add_cancel h2]) k x).1, Tq, Oq, Oq, c21, c22, c23, c31, c32, c33, Op_iter _ _ _ _ d0, Op_iter _ _ _ _ d0]
  simp only
  rw [pow_add, mul_assoc, mul_left_comm, ← mul_assoc]

theorem lt_cut (N t : ℕ) : (N : ℚ) / 2 ^ t ≤ (Nat.succ (N >>> t) : ℕ) := by
  rw [Nat.shiftRight_eq_div_pow, div_le_iff₀ (by positivity)]
  have := (Nat.lt_mul_div_succ N (b := 2 ^ t) (by positivity)).le
  rw [mul_comm] at this; exact_mod_cast this

section
variable {W E M q CS r : ℕ} {T : ℕ → ℕ → List (List ℕ)} {G R : ℕ → ℕ}

theorem slack {L : ℕ} (hL : L ≤ 4) (hw : E + 1 + 4 * q + (M + 1) ≤ W) {n : ℕ} (hn : n ≤ q) : 2 ^ (M + 1) * ((2 ^ (E + 1) - 1) * (2 ^ L) ^ n) < 2 ^ W := by
  have h1 : (2 ^ L) ^ n ≤ 2 ^ (4 * q) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hL hn)
  have h2 : 2 ^ (E + 1) - 1 < 2 ^ (E + 1) := Nat.sub_lt (by positivity) one_pos
  calc 2 ^ (M + 1) * ((2 ^ (E + 1) - 1) * (2 ^ L) ^ n) ≤ 2 ^ (M + 1) * ((2 ^ (E + 1) - 1) * 2 ^ (4 * q)) := by gcongr
    _ < 2 ^ (M + 1) * (2 ^ (E + 1) * 2 ^ (4 * q)) := by gcongr
    _ = 2 ^ (E + 1 + 4 * q + (M + 1)) := by ring
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hw

/-- Values as rationals. -/
def Vq (W E : ℕ) (G R : ℕ → ℕ) : Fn3 := fun x l k => (stv W G R x l k : ℚ) / 2 ^ E

theorem capc_le (hr : r < 14) (hw : E + 1 + 4 * q + (M + 1) ≤ W) (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ 2 ^ (E + 1) - 1)
    (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ 2 ^ (E + 1) - 1) {s h o : ℕ} (hq : s + h + o = q) :
    capV r s h o (Vq W E G R) ≤ (capc W (roundL r) q (2 ^ roundL r - hb r) (hb r) G R h s : ℕ) / 2 ^ E := by
  obtain ⟨h1, h2, h3⟩ := hb_le r hr
  have hW : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have e0 : q - h - s = o := by omega
  have b0 := slack (L := roundL r) h3 hw le_rfl
  have b1 : (2 ^ (E + 1) - 1) * (2 ^ roundL r) ^ (h + o) < 2 ^ W :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt (slack (L := roundL r) h3 hw (by omega))
  have hc : 2 ^ roundL r - hb r + hb r = 2 ^ roundL r := Nat.sub_add_cancel h2
  have ub := fun x => (Uu_dg (D := 2 ^ (E + 1) - 1) (c := 2 ^ roundL r - hb r) hW h1 hG hR (h := h) (o := o) (by rwa [hc]) 0 x).2
  rw [hc] at ub
  have e1 : capc W (roundL r) q (2 ^ roundL r - hb r) (hb r) G R h s = Nat.succ ((∑ x ∈ range (s + 1), s.choose x * hb r ^ x * (2 ^ roundL r - hb r) ^ (s - x) *
      dg (2 ^ W) (Uu W (2 ^ roundL r - hb r) (hb r) G R h o 0) x) >>> (roundL r * q)) := by
    rw [← cap_dg hW ub, ← e0, ← sl_eq]
    · rfl
    · rw [hc, ← mul_assoc, mul_comm ((2 ^ roundL r) ^ s), mul_assoc, ← pow_add, show s + (h + o) = q by omega]
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt b0
  rw [e1]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (lt_cut _ _) (by positivity))
  rw [capV]
  push_cast
  rw [sum_div, sum_div]
  refine sum_congr rfl fun x _ => ?_
  unfold Vq
  rw [Tq_eq hr hW hG hR b1, pow_mul, ← hq, add_assoc, pow_add _ s]
  have : (2 : ℚ) ^ roundL r ≠ 0 := by positivity
  push_cast
  field_simp

theorem celc_le (hr : r < 14) (hw : E + 1 + 4 * q + (M + 1) ≤ W) (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ 2 ^ (E + 1) - 1)
    (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ 2 ^ (E + 1) - 1) {s h o a : ℕ} (hq : s + h + o = q) {p : ℕ → ℕ → ℚ} (hp : RowOk M s p (T s a)) :
    ∑ x ∈ range (s + 1), ∑ e ∈ range (s + 1), p x e * Tq r h o (Vq W E G R) x 0 e ≤
      (celc W (roundL r) M q (2 ^ roundL r - hb r) (hb r) T G R h s a : ℕ) / 2 ^ E := by
  obtain ⟨h1, h2, h3⟩ := hb_le r hr
  have hW : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  have e0 : q - h - s = o := by omega
  have b0 := slack (L := roundL r) h3 hw (n := h + o) (by omega)
  have b1 : (2 ^ (E + 1) - 1) * (2 ^ roundL r) ^ (h + o) < 2 ^ W := (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt b0
  have hc : 2 ^ roundL r - hb r + hb r = 2 ^ roundL r := Nat.sub_add_cancel h2
  have ub := fun k x => (Uu_dg (D := 2 ^ (E + 1) - 1) (c := 2 ^ roundL r - hb r) hW h1 hG hR (h := h) (o := o) (by rwa [hc]) k x).2
  rw [hc] at ub
  set U := Uu W (2 ^ roundL r - hb r) (hb r) G R h o with hU
  have e1 : celc W (roundL r) M q (2 ^ roundL r - hb r) (hb r) T G R h s a =
      Nat.succ ((∑ e ∈ range (T s a).length, ∑ x ∈ range (s + 1), ((T s a).getD e []).getD x 0 * dg (2 ^ W) (U e) x) >>> (M + roundL r * (h + o))) := by
    rw [← dot_dg hW U ub _ hp.len ((Nat.mul_le_mul_right _ hp.sum).trans_lt b0), hU, ← e0, ← sl_eq]
    rfl
  rw [e1]
  refine le_trans ?_ (div_le_div_of_nonneg_right (lt_cut _ _) (by positivity))
  have e2 : ∀ f : ℕ → ℕ → ℕ, (∑ e ∈ range (s + 1), ∑ x ∈ range (s + 1), ((T s a).getD e []).getD x 0 * f e x) ≤
      ∑ e ∈ range (T s a).length, ∑ x ∈ range (s + 1), ((T s a).getD e []).getD x 0 * f e x := fun f => by
    rcases le_total (s + 1) (T s a).length with hl | hl
    · exact sum_le_sum_of_subset (range_subset_range.mpr hl)
    · refine (sum_subset (range_subset_range.mpr hl) fun e _ he => ?_).ge
      have : (T s a).getD e [] = [] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using he)]; rfl
      simp only [this, List.getD_nil, zero_mul, sum_const_zero]
  have e3 := e2 fun e x => dg (2 ^ W) (U e) x
  rw [sum_comm]
  calc ∑ e ∈ range (s + 1), ∑ x ∈ range (s + 1), p x e * Tq r h o (Vq W E G R) x 0 e
      ≤ ∑ e ∈ range (s + 1), ∑ x ∈ range (s + 1), (((T s a).getD e []).getD x 0 * dg (2 ^ W) (U e) x : ℕ) / (2 ^ (M + roundL r * (h + o)) * 2 ^ E : ℚ) := by
        refine sum_le_sum fun e he => sum_le_sum fun x hx => ?_
        unfold Vq
        rw [Tq_eq hr hW hG hR b1]
        refine (mul_le_mul_of_nonneg_right (hp.le x (Nat.lt_succ_iff.mp (mem_range.mp hx)) e (Nat.lt_succ_iff.mp (mem_range.mp he))) (by positivity)).trans_eq ?_
        rw [div_mul_div_comm, pow_add _ M, pow_mul]; push_cast; rw [mul_assoc]
    _ = ((∑ e ∈ range (s + 1), ∑ x ∈ range (s + 1), ((T s a).getD e []).getD x 0 * dg (2 ^ W) (U e) x : ℕ) : ℚ) / (2 ^ (M + roundL r * (h + o)) * 2 ^ E) := by
        push_cast; simp only [sum_div]
    _ ≤ _ := by rw [← div_div]; gcongr

variable {I : Type} [Fintype I] [DecidableEq I] {G' R' : ℕ → ℕ}

/-- **One round of the program.** -/
theorem round_le {r : Fin 15} (hr : r.val < 14) (hI : Fintype.card I = q) (hw : E + 1 + 4 * q + (M + 1) ≤ W)
    (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ 2 ^ (E + 1) - 1) (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ 2 ^ (E + 1) - 1)
    (hT : ∀ s < CS, ∀ a < 8, a ≤ s → RowOk M s (pr r a (s - a)) (T s a))
    (ok : ∀ h ≤ q, okR W (roundL r) M q CS (2 ^ roundL r - hb r) (hb r) T G R G' R' h = true)
    {F : (I → Fin 4) → ℚ} (g : Good F) (hF : ∀ τ, F τ ≤ Vq W E G R (num τ 0) (num τ 1) (num τ 2)) (κ : I → Fin 4) :
    Stp (Cov r) (Nx r) F κ ≤ Vq W E G' R' (num κ 0) (num κ 1) (num κ 2) := by
  have hq := num_sum κ
  rw [hI] at hq
  have ex := exact_le hr hF κ
  have cp := (cap_le hr g hF κ).trans (capc_le (M := M) hr hw hG hR hq)
  set a := num κ 0
  set b := num κ 1
  set h := num κ 2
  set s := a + b with hs
  have o1 := all_eq.mp (ok h (by omega)) s (Nat.lt_succ_of_le (by change s ≤ q - h; omega))
  by_cases c1 : cond (Nat.ble 8 s) (Nat.ble (capc W (roundL r) q (2 ^ roundL r - hb r) (hb r) G R h s) (sl W (R' h) (Nat.sub s 8))) true = true
  swap
  · rw [Bool.not_eq_true] at c1; rw [c1] at o1; exact absurd o1 (by simp)
  rw [c1, cond_true, all_eq] at o1
  unfold Vq stv
  by_cases ha : a < 8
  · rw [if_pos ha]
    have o2 := Nat.le_of_ble_eq_true (o1 a (by cases h8 : Nat.ble 8 s; exacts [Nat.lt_succ_of_le (by omega), ha]))
    rw [sl_eq, show Nat.add a (Nat.mul 8 (Nat.sub s a)) = a + 8 * b from by change a + 8 * (s - a) = _; rw [hs, Nat.add_sub_cancel_left]] at o2
    refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr o2) (by positivity))
    cases hC : Nat.ble CS s
    · rw [cond_false]
      have hs' : s < CS := by by_contra h'; rw [Nat.ble_eq_true_of_le (not_lt.mp h')] at hC; exact absurd hC (by simp)
      have hp := hT s hs' a ha (Nat.le_add_right _ _)
      rw [hs, Nat.add_sub_cancel_left, ← hs] at hp
      exact ex.trans (celc_le hr hw hG hR hq hp)
    · rw [cond_true]; exact cp
  · rw [if_neg ha]
    rw [Nat.ble_eq_true_of_le (show 8 ≤ s by omega), cond_true, sl_eq, show Nat.sub s 8 = a - 8 + b from by change s - 8 = _; omega] at c1
    exact cp.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_ble_eq_true c1)) (by positivity))
end

end ShrincsGolfCandidate.S2795.Mean
