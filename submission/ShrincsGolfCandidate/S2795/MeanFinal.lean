import ShrincsGolfCandidate.S2795.MeanSound
set_option debug.skipKernelTC true

/-!
# From the kernel checks to the mean (`MeanFinal.lean`)

`mean_le`: if the checks of all rounds pass for the packed states `G r`, `R r`, the mean direct coverage after `q` signatures is at most `t / 2 ^ 200`.
-/

namespace ShrincsGolfCandidate.S2795.Mean

open Finset

theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem ch_eq : ∀ n k : ℕ, ch n k = n.choose k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | n + 1, k + 1 => by rw [Nat.choose_succ_succ, ← ch_eq n, ← ch_eq n]; rfl

/-! ### First owners -/

/-- First owners of each class, for target `t`. -/
def n0 (U t : ℕ) (c : Fin 4) : ℕ := ((range 64).filter fun u => clsN 0 (u % U) (t % U) = c).card

/-- Weights of owner, group, low bits, others. -/
def wts (U : ℕ) : Fin 4 → ℕ := if U = 16 then ![4, 0, 28, 32] else if U = 32 then ![2, 0, 30, 32] else ![1, 1, 30, 32]

theorem n0_eq : ∀ U ∈ [16, 32, 64], ∀ t < 64, ∀ c, n0 U t c = wts U c := by decide +kernel

/-- Sum over the split of `s` into owner and group. -/
def spl (w : Fin 4 → ℕ) (f : Fn3) (s h : ℕ) : ℚ := ∑ a ∈ range (s + 1), (s.choose a * w 0 ^ a * w 1 ^ (s - a) : ℕ) * f a (s - a) h

theorem Lam_C (f : Fn3) (c : ℚ) (p : Pl) : Lam f (MvPolynomial.C c * p) = c * Lam f p := by rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

theorem start_sum {U : ℕ} (hU : U ∈ [16, 32, 64]) (q : ℕ) (f : Fn3) (t : Fin 64) :
    ∑ u : Fin q → Fin 64, f (num (fun i => clsN 0 ((u i).val % U) (t.val % U)) 0) (num (fun i => clsN 0 ((u i).val % U) (t.val % U)) 1)
      (num (fun i => clsN 0 ((u i).val % U) (t.val % U)) 2) =
    ∑ h ∈ range (q + 1), ∑ s ∈ range (q - h + 1), (q.choose h * (q - h).choose s * wts U 2 ^ h * wts U 3 ^ (q - h - s) : ℕ) * spl (wts U) f s h := by
  have e1 : ∑ u : Fin 64, mon (clsN 0 (u.val % U) (t.val % U)) = MvPolynomial.C (wts U 2 : ℚ) * MvPolynomial.X 2 +
      ((MvPolynomial.C (wts U 0 : ℚ) * MvPolynomial.X 0 + MvPolynomial.C (wts U 1 : ℚ) * MvPolynomial.X 1) + MvPolynomial.C (wts U 3 : ℚ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun u => mon (clsN 0 (u % U) (t.val % U))) 64, ← sum_fiberwise (g := fun u => clsN 0 (u % U) (t.val % U)), Fin.sum_univ_four]
    have : ∀ c : Fin 4, ∑ u ∈ (range 64).filter (fun u => clsN 0 (u % U) (t.val % U) = c), mon (clsN 0 (u % U) (t.val % U)) = MvPolynomial.C (wts U c : ℚ) * mon c := fun c => by
      rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, ← n0_eq U hU t t.isLt c, nsmul_eq_mul, map_natCast]; rfl
    rw [this, this, this, this]; simp only [mon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]; ring
  have e2 := sum_pi (S := Pl) (fun _ : Fin q => (0 : Fin 4)) fun _ (u : Fin 64) => mon (clsN 0 (u.val % U) (t.val % U))
  have k0 : num (fun _ : Fin q => (0 : Fin 4)) 0 = q := by simp [num]
  have k1 : ∀ c : Fin 4, c ≠ 0 → num (fun _ : Fin q => (0 : Fin 4)) c = 0 := fun c hc => by simp [num, hc.symm]
  rw [k0, k1 1 (by decide), k1 2 (by decide), k1 3 (by decide), pow_zero, mul_one, mul_one, mul_one, e1] at e2
  have e3 := congrArg (Lam f) e2
  rw [map_sum] at e3
  refine (sum_congr rfl fun u _ => (Lam_cls f fun i => clsN 0 ((u i).val % U) (t.val % U)).symm).trans (e3.trans ?_)
  rw [add_pow, map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [add_pow, mul_sum, sum_mul, map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [add_pow, sum_mul, sum_mul, mul_sum, sum_mul, map_sum, spl, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Lam_xxx f a (s - a) h, ← Lam_C, ← Lam_C]
  congr 1
  push_cast; simp only [map_mul, map_pow, map_natCast]; ring

/-! ### The whole chain -/

/-- Round 0, as a function of the class numbers. -/
noncomputable def f0 (q CS : ℕ) (v : Fn3) : Fn3 := fun a b h =>
  if a + b < CS then ∑ x ∈ range (a + b + 1), ∑ e ∈ range (a + b + 1), pr 0 a b x e * Tq 0 h (q - (a + b) - h) v x 0 e
  else capV 0 (a + b) h (q - (a + b) - h) v

/-- Law of round 0 for `s` signatures in owner and group. -/
noncomputable def pU (w : Fin 4 → ℕ) (s x e : ℕ) : ℚ := (∑ a ∈ range (s + 1), (s.choose a * w 0 ^ a * w 1 ^ (s - a) : ℕ) * pr 0 a (s - a) x e) / (w 0 + w 1 : ℕ) ^ s

theorem spl_f0 {W E M q CS s h c : ℕ} {w : Fin 4 → ℕ} (hw0 : 0 < w 0 + w 1) {T : ℕ → ℕ → List (List ℕ)} {G R : ℕ → ℕ} (hw : E + 1 + 4 * q + (M + 1) ≤ W)
    (hG : ∀ k i, dg (2 ^ W) (G k) i ≤ 2 ^ (E + 1) - 1) (hR : ∀ k i, dg (2 ^ W) (R k) i ≤ 2 ^ (E + 1) - 1) (hT : s < CS → RowOk M s (pU w s) (T s c))
    (hq : s + h ≤ q) : spl w (f0 q CS (Vq W E G R)) s h ≤ (w 0 + w 1 : ℕ) ^ s * (cel0 W M q CS T G R c h s : ℕ) / 2 ^ E := by
  have hp : (0 : ℚ) < (w 0 + w 1 : ℕ) ^ s := by positivity
  have hq' : s + h + (q - s - h) = q := by omega
  have e0 : ∀ a ∈ range (s + 1), a + (s - a) = s := fun a ha => by have := mem_range.mp ha; omega
  unfold spl f0 cel0
  rw [sum_congr rfl fun a ha => by rw [e0 a ha]]
  by_cases hs : s < CS
  · have hc : Nat.ble CS s = false := by by_contra h'; rw [Bool.not_eq_false] at h'; exact absurd (Nat.le_of_ble_eq_true h') (by omega)
    have := celc_le (T := T) (a := c) (r := 0) (by norm_num) hw hG hR hq' (hT hs)
    rw [hc, cond_false, mul_div_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this hp.le)
    simp only [if_pos hs, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [pU, ← mul_assoc, mul_div_cancel₀ _ hp.ne', sum_mul]
    exact sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  · have := capc_le (M := M) (r := 0) (by norm_num) hw hG hR hq'
    rw [Nat.ble_eq_true_of_le (not_lt.mp hs), cond_true, mul_div_assoc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this hp.le)
    simp only [if_neg hs]
    rw [← sum_mul]
    congr 1
    push_cast
    rw [add_pow]
    exact sum_congr rfl fun a _ => by ring

section
attribute [local instance 10] Classical.propDecidable

theorem one_le_V {W E q : ℕ} {l : List ℕ} {G R : ℕ → ℕ} (hl : ∀ a < 8, lastV a ≤ (nth 0 l a : ℕ) / 2 ^ E) (ok : okS W E q l G R = true)
    {F : (Fin q → Fin 4) → ℚ} (g : Good F) (κ : Fin q → Fin 4) : Stp (Cov 14) (Nx 14) F κ ≤ Vq W E G R (num κ 0) (num κ 1) (num κ 2) := by
  have hq := num_sum κ
  rw [Fintype.card_fin] at hq
  have b0 := last_le g κ
  have b1 := (g.stp (C := Cov 14) (nx := Nx 14) (fun τ τ' d h => Cov_mono 14 τ τ' d h) fun τ τ' d h => Nx_mono 14 τ τ' d h).one κ
  set a := num κ 0
  set b := num κ 1
  set h := num κ 2
  set s := a + b with hs
  have o1 := all_eq.mp (all_eq.mp ok h (Nat.lt_succ_of_le (by omega))) s (Nat.lt_succ_of_le (by change s ≤ q - h; omega))
  by_cases c1 : cond (Nat.ble 8 s) (Nat.ble (Nat.pow 2 E) (sl W (R h) (Nat.sub s 8))) true = true
  swap
  · rw [Bool.not_eq_true] at c1; rw [c1] at o1; exact absurd o1 (by simp)
  rw [c1, cond_true, all_eq] at o1
  unfold Vq stv
  by_cases ha : a < 8
  · rw [if_pos ha]
    have o2 := Nat.le_of_ble_eq_true (o1 a (by cases h8 : Nat.ble 8 s; exacts [Nat.lt_succ_of_le (by omega), ha]))
    rw [sl_eq, show Nat.add a (Nat.mul 8 (Nat.sub s a)) = a + 8 * b from by change a + 8 * (s - a) = _; rw [hs, Nat.add_sub_cancel_left]] at o2
    exact (b0.trans (hl a ha)).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr o2) (by positivity))
  · rw [if_neg ha]
    rw [Nat.ble_eq_true_of_le (show 8 ≤ s by omega), cond_true, sl_eq, show Nat.sub s 8 = a - 8 + b from by change s - 8 = _; omega] at c1
    rw [le_div_iff₀ (by positivity)]
    have := Nat.le_of_ble_eq_true c1
    calc _ ≤ 1 * (2 : ℚ) ^ E := mul_le_mul_of_nonneg_right b1 (by positivity)
      _ = ((2 ^ E : ℕ) : ℚ) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.mpr this

/-- **All rounds.** `G r`, `R r` are the states before round `r`. -/
theorem mean_le {U W E M q CS t : ℕ} (c : ℕ) (hU : U ∈ [16, 32, 64]) (cs : ℕ → ℕ) (T : ℕ → ℕ → ℕ → List (List ℕ)) (T0 : ℕ → ℕ → List (List ℕ)) (G R : ℕ → ℕ → ℕ)
    {l : List ℕ} (hw : E + 1 + 4 * q + (M + 1) ≤ W) (hl : ∀ a < 8, lastV a ≤ (nth 0 l a : ℕ) / 2 ^ E)
    (hT : ∀ r, 1 ≤ r → r < 14 → ∀ s < cs r, ∀ a < 8, a ≤ s → RowOk M s (pr r a (s - a)) (T r s a))
    (hT0 : ∀ s < CS, RowOk M s (pU (wts U) s) (T0 s c))
    (hG : ∀ r, 1 ≤ r → r ≤ 14 → ∀ k i, dg (2 ^ W) (G r k) i ≤ 2 ^ (E + 1) - 1) (hR : ∀ r, 1 ≤ r → r ≤ 14 → ∀ k i, dg (2 ^ W) (R r k) i ≤ 2 ^ (E + 1) - 1)
    (okl : okS W E q l (G 14) (R 14) = true)
    (ok : ∀ r, 1 ≤ r → r < 14 → ∀ h ≤ q, okR W (roundL r) M q (cs r) (2 ^ roundL r - hb r) (hb r) (T r) (G (r + 1)) (R (r + 1)) (G r) (R r) h = true)
    (okf : ok0 E q t (wts U 0 + wts U 1) (wts U 2) (wts U 3) (cel0 W M q CS T0 (G 1) (R 1) c) = true) : avgSig q (covDir U) ≤ t / 2 ^ 200 := by
  have hU' : U = 16 ∨ U = 32 ∨ U = 64 := by simpa using hU
  have hw0 : 0 < wts U 0 + wts U 1 := by rcases hU' with rfl | rfl | rfl <;> decide
  set v := Vq W E (G 1) (R 1)
  have hV : ∀ κ : Fin q → Fin 4, Val (Fin q) κ ≤ f0 q CS v (num κ 0) (num κ 1) (num κ 2) := by
    refine (Fg_le 15 (fun r => Rd (Fin q) r) (fun r => Cov r) (fun r => Nx r) (fun r τ τ' d h => Cov_mono r τ τ' d h) (fun r τ τ' d h => Nx_mono r τ τ' d h)
      (fun i κ => if i.val = 0 then f0 q CS v (num κ 0) (num κ 1) (num κ 2) else if i.val = 15 then 1 else Vq W E (G i) (R i) (num κ 0) (num κ 1) (num κ 2))
      (fun _ => le_of_eq (by simp)) ?_).2
    intro i F g hF κ
    have hq := num_sum κ
    rw [Fintype.card_fin] at hq
    rcases Nat.lt_or_ge i.val 14 with h14 | h14
    · have hF' : ∀ τ, F τ ≤ Vq W E (G (i + 1)) (R (i + 1)) (num τ 0) (num τ 1) (num τ 2) := fun τ => by
        have := hF τ
        rwa [if_neg (by rw [Fin.val_succ]; omega), if_neg (by rw [Fin.val_succ]; omega), Fin.val_succ] at this
      rcases Nat.eq_zero_or_pos i.val with h0 | h0
      · obtain rfl : i = 0 := Fin.ext h0
        rw [if_pos (by rfl)]
        unfold f0
        rw [show q - (num κ 0 + num κ 1) - num κ 2 = num κ 3 by omega]
        split_ifs
        · exact exact_le (r := 0) h14 hF' κ
        · exact cap_le (r := 0) h14 g hF' κ
      · rw [if_neg (by rw [Fin.val_castSucc]; omega), if_neg (by rw [Fin.val_castSucc]; omega), Fin.val_castSucc]
        exact round_le (r := i) h14 (Fintype.card_fin q) hw (hG _ (by omega) (by omega)) (hR _ (by omega) (by omega)) (hT i h0 h14) (ok i h0 h14) g hF' κ
    · obtain rfl : i = 14 := Fin.ext (by have := i.isLt; change i.val = 14; omega)
      exact one_le_V hl okl g κ
  refine (mean_le_chain hU' q).trans ?_
  have key : ∀ t : Fin 64, ∑ u : Fin q → Fin 64, Val (Fin q) (fun i => clsN 0 ((u i).val % U) (t.val % U)) ≤
      (fin0 q (wts U 0 + wts U 1) (wts U 2) (wts U 3) (cel0 W M q CS T0 (G 1) (R 1) c) : ℕ) / 2 ^ E := fun t => by
    refine (sum_le_sum fun u _ => hV _).trans ?_
    rw [start_sum hU q (f0 q CS v) t]
    unfold fin0
    rw [sumN_eq, Nat.cast_sum, sum_div]
    refine sum_le_sum fun h hh => ?_
    have hh := mem_range.mp hh
    rw [sumN_eq]
    change _ ≤ ((ch q h * wts U 2 ^ h * ∑ s ∈ range (q - h + 1), ch (q - h) s * ((wts U 0 + wts U 1) ^ s * wts U 3 ^ (q - h - s)) *
      cel0 W M q CS T0 (G 1) (R 1) c h s : ℕ) : ℚ) / 2 ^ E
    rw [mul_sum, Nat.cast_sum, sum_div]
    refine sum_le_sum fun s hs => ?_
    have hs := mem_range.mp hs
    refine (mul_le_mul_of_nonneg_left (spl_f0 (c := c) hw0 hw (hG 1 le_rfl (by norm_num)) (hR 1 le_rfl (by norm_num)) (hT0 s) (by omega)) (Nat.cast_nonneg _)).trans_eq ?_
    rw [ch_eq, ch_eq]; push_cast; ring
  have fin := Nat.le_of_ble_eq_true okf
  change fin0 q _ _ _ _ * 2 ^ 200 ≤ t * (64 ^ q * 2 ^ E) at fin
  set N := fin0 q (wts U 0 + wts U 1) (wts U 2) (wts U 3) (cel0 W M q CS T0 (G 1) (R 1) c)
  have fin' : (N : ℚ) * 2 ^ 200 ≤ t * (64 ^ q * 2 ^ E) := by exact_mod_cast fin
  have tl : (N : ℚ) / 2 ^ E ≤ t / 2 ^ 200 * 64 ^ q := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]; exact fin'
  unfold umean
  have cd : (Fintype.card ((Fin q → Fin 64) × Fin 64) : ℚ) = 64 ^ q * 64 := by simp
  rw [cd, div_le_iff₀ (by positivity), Fintype.sum_prod_type_right]
  refine (sum_le_sum fun t _ => (key t).trans tl).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
end

end ShrincsGolfCandidate.S2795.Mean
