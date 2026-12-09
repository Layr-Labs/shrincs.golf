import ShrincsGolfCandidate.S2795.PairTJLaw
import ShrincsGolfCandidate.S2795.PairTJProg
import ShrincsGolfCandidate.S2795.PairKSSound

/-!
# The kernel check proves the joint law of two owners (`TjSound.lean`)
-/
namespace P512S
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open Finset P512L P512D
open PD0
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_mono umean_const)
open ShrincsGolfCandidate.M167_2832.SplitLocal (get fo mp tab get_tab get_eq fo_eq sumR)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack)

theorem ndv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmd (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem tab_sum {α : Type} (n : ℕ) (g : ℕ → α) (f : α → ℕ) : ((tab n g).map f).sum = ∑ i ∈ range n, f (g i) := by
  have : ∀ l : List ℕ, ((mp g l).map f).sum = (l.map fun i => f (g i)).sum := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
  exact (this _).trans (sumR _ _)

theorem filS_sum (S : ℕ) (f : List ℕ → ℕ) (l : List (List ℕ)) :
    ((filS S l).map f).sum = (l.map fun e => if Nat.land (get 0 e 0) S = get 0 e 0 then f e else 0).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have h : filS S (e :: l) = cond (Nat.beq (Nat.land (get 0 e 0) S) (get 0 e 0)) (e :: filS S l) (filS S l) := rfl
    rw [h, cond_beq, List.map_cons, List.sum_cons]
    split_ifs
    · rw [List.map_cons, List.sum_cons, ih]
    · rw [ih, zero_add]

/-- Words of one own signature at a grid point. -/
def W4p (p : ℕ × ℕ × ℕ) : Fin 4 → ℕ := W4 p.1 p.2.1 p.2.2
noncomputable def LSg : List (List (List ℕ)) := tab 8 fun S => filS S gps

/-- One part of the own factor. -/
theorem tow_eq {S : ℕ} (hS : S < 8) (X n a : ℕ) (ha : a < 8) {t : ℕ} (ht : t = 1 ∨ t = 2) :
    ((get 0 (tow (get [] LSg S) X n t) a : ℕ) : ℤ) = ∑ x ∈ range 10, ∑ y ∈ range 10, ∑ z ∈ range 8, if fl x y z ⊆ Sb S then
      ((get 0 (gpt x y z) t : ℕ) : ℤ) * lin4 (n % 30 / 6) (n % 6 / 2) (n % 2) (fun c => W4 x y z c * if c = 3 then (X : ℤ) else 1) ^ a else 0 := by
  unfold tow LSg
  rw [get_tab _ _ ha, get_tab _ _ hS, an_eq, zero_add, filS_sum, gps_sum _ fun e e1 e2 => by rcases ht with rfl | rfl <;> simp [e1, e2], Nat.cast_sum, ← sum800]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_range] at hm
  have hx : m / 80 < 10 := by omega
  have hy : m / 8 % 10 < 10 := by omega
  have hz : m % 8 < 8 := by omega
  generalize m / 80 = x at hx ⊢
  generalize m / 8 % 10 = y at hy ⊢
  generalize m % 8 = z at hz ⊢
  obtain ⟨f1, f2⟩ := fc_eq x y z
  rw [show get 0 (gpt x y z) 0 = fc x y z from rfl]
  simp only [land_sub _ f1 S hS, f2]
  split_ifs
  · have w0 := gpt_wd (d := 0) (by norm_num) hx hy hz
    have w1 := gpt_wd (d := 1) (by norm_num) hx hy hz
    have w2 := gpt_wd (d := 2) (by norm_num) hx hy hz
    have w3 : get 0 (gpt x y z) 3 = Tc x y z := TT_eq hx hy hz
    unfold tli
    rw [show get 0 (gpt x y z) 5 = _ from w0, show get 0 (gpt x y z) 6 = _ from w1, show get 0 (gpt x y z) 7 = _ from w2, w3]
    unfold lin4
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.sub_eq, ndv, nmd, W4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    simp
  · rfl

noncomputable def APg (X t : ℕ) : List (List ℕ) := tPN LSg X t
/-- Factor of term `n` for owner load `a`. -/
noncomputable def Fa (X n a : ℕ) : ℕ := get 0 (trc (APg X 1) (APg X 2) n) (a + 3)
/-- The positive parts are not below the negative parts. -/
def PNok (X : ℕ) : Prop := ∀ n < 240, ∀ a < 8, get 0 (get [] (APg X 2) n) a ≤ get 0 (get [] (APg X 1) n) a

theorem Fa_get (X n a : ℕ) : Fa X n a = get 0 (tab 9 fun a => cond (Nat.beq a 8) 1 (Nat.sub (get 0 (get [] (APg X 1) n) a) (get 0 (get [] (APg X 2) n) a))) a := rfl
theorem Fa8 (X n : ℕ) : Fa X n 8 = 1 := by
  rw [Fa_get, get_tab _ _ (by norm_num)]; rfl

theorem Fa_eq {X : ℕ} (h : PNok X) {n a : ℕ} (hn : n < 240) (ha : a < 8) :
    (Fa X n a : ℤ) = facS grd kap W4p X a (Sb (n / 30)) (n % 30 / 6) (n % 6 / 2) (n % 2) := by
  have h1 : Fa X n a = get 0 (get [] (APg X 1) n) a - get 0 (get [] (APg X 2) n) a := by
    rw [Fa_get, get_tab _ _ (by omega), cond_beq, if_neg (by omega)]; rfl
  rw [h1, Nat.cast_sub (h n hn a ha)]
  unfold APg tPN
  have hS : n / 30 < 8 := by omega
  rw [get_tab _ _ hn, get_tab _ _ hn]
  simp only [ndv]
  rw [tow_eq hS X n a ha (Or.inl rfl), tow_eq hS X n a ha (Or.inr rfl)]
  unfold facS grd
  rw [sum_product, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold kap W4p
  rw [nu_gpt]
  split_ifs <;> ring

/-! ### Sum over the terms -/
theorem tc_chk : ∀ n < 240, ((TCP.getD n 0 : ℕ) : ℤ) - (TCN.getD n 0 : ℕ) = eC (Sb (n / 30)) (n % 30 / 6) (n % 6 / 2) (n % 2) := by
  decide +kernel

theorem sum240 (f : ℕ → ℕ → ℕ → ℕ → ℤ) : ∑ n ∈ range 240, f (n / 30) (n % 30 / 6) (n % 6 / 2) (n % 2) =
    ∑ S ∈ range 8, ∑ i ∈ range 5, ∑ j ∈ range 3, ∑ k ∈ range 2, f S i j k := by
  simp_rw [← sum_product']
  refine sum_bij' (fun n _ => (n / 30, n % 30 / 6, n % 6 / 2, n % 2)) (fun p _ => p.1 * 30 + p.2.1 * 6 + p.2.2.1 * 2 + p.2.2.2) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_product, mem_range] at hi ⊢; omega
  · intro p hp; simp only [mem_product, mem_range] at hp ⊢; omega
  · intro i hi; simp only [mem_range] at hi ⊢; omega
  · rintro ⟨a, b, c, d⟩ hp
    simp only [mem_product, mem_range] at hp
    simp only [Prod.mk.injEq]; omega
  · intro i _; rfl

noncomputable def TLg (X : ℕ) : List (List (List ℕ)) := tab 8 fun m => fil m (tab 240 (trc (APg X 1) (APg X 2)))

theorem tms_lt {n : ℕ} : tms n < 8 := by unfold tms; simp only [Nat.add_eq, ndv, nmd]; omega

theorem tS_eq (X q a b c t : ℕ) (hc : c ≤ q) : tS (tG (TLg X) a b t) (get [] (tpw X q) c) =
    ∑ n ∈ range 240, get 0 (trc (APg X 1) (APg X 2) n) t * (Fa X n a * Fa X n b) * (X + (7 - tms n)) ^ c := by
  unfold tS
  rw [an8]
  have e : ∀ m ∈ range 8, Nat.mul (get 0 (tG (TLg X) a b t) m) (get 0 (get [] (tpw X q) c) m) = ∑ n ∈ range 240,
      if tms n = m then get 0 (trc (APg X 1) (APg X 2) n) t * (Fa X n a * Fa X n b) * (X + (7 - m)) ^ c else 0 := fun m hm => by
    rw [mem_range] at hm
    unfold tG tpw TLg
    rw [get_tab _ _ hm, get_tab _ _ hm, get_tab _ _ (Nat.lt_succ_of_le hc), get_tab _ _ hm, an_eq, zero_add, fil_sum, tab_sum, Nat.mul_eq, sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [show get 0 (trc (APg X 1) (APg X 2) n) 0 = tms n from rfl, ite_mul, zero_mul]; rfl
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_ite_eq (range 8), if_pos (mem_range.mpr tms_lt)]

noncomputable def zT (X q a b s : ℕ) : ℕ := Nat.sub (tS (tG (TLg X) a b 1) (get [] (tpw X q) (Nat.sub (Nat.sub s (dg a)) (dg b))))
  (tS (tG (TLg X) a b 2) (get [] (tpw X q) (Nat.sub (Nat.sub s (dg a)) (dg b))))

theorem dg_eq (a : ℕ) : dg a = if a = 8 then 0 else a := cond_beq _ _ _ _
theorem dw_eq (a : ℕ) : dw a = if a = 8 then 0 else a + 1 := cond_beq _ _ _ _

section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- One owner: an exact factor below load 8, factor 1 from load 8 on. -/
theorem own_fac {X : ℕ} (h : PNok X) (M : Finset Z) (l : Leaf) : ∃ (M0 : Finset Z) (P : Finset (ℕ × ℕ × ℕ)) (κ : ℕ × ℕ × ℕ → Finset (Fin 3) → ℤ)
    (w : ℕ × ℕ × ℕ → Fin 4 → ℕ) (f : (Z → Leaf) → ℕ), M0 ⊆ M ∧ M0.card = dg (min M.card 8) ∧
      (∀ r, (f r : ℤ) = ∑ p ∈ P, κ p (opn l r) * ∏ i ∈ M0, (w p (cls l (r i)) : ℤ)) ∧
      (∀ r, (umean (M → Wd) fun v => frZ M l r v) * 47 ^ dw (min M.card 8) ≤ f r) ∧ (∀ r, f r ≤ 47 ^ 8) ∧
      ∀ n < 240, (Fa X n (min M.card 8) : ℤ) = facS P κ w X M0.card (Sb (n / 30)) (n % 30 / 6) (n % 6 / 2) (n % 2) := by
  have cW : Fintype.card (M → Wd) = 47 ^ M.card := by rw [Fintype.card_fun, card_wd, Fintype.card_coe]
  rcases Nat.lt_or_ge M.card 8 with ha | ha
  · refine ⟨M, grd, kap, W4p, fun r => ∑ v : M → Wd, tw M l r v, Subset.rfl, ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun n hn => ?_⟩
    · rw [min_eq_left ha.le, dg_eq, if_neg (by omega)]
    · rw [Nat.cast_sum]; exact fixA M l r
    · rw [min_eq_left ha.le, dw_eq, if_neg (by omega)]
      unfold umean
      rw [cW, pow_succ, ← mul_assoc]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity), sum_mul]
      exact sum_le_sum fun v _ => (le_div_iff₀ (by norm_num)).mp (frZ_le_tw M l r v)
    · refine (sum_le_sum fun v _ => (Tc_le _ _ _ : tw M l r v ≤ 47)).trans ?_
      rw [sum_const, card_univ, cW, smul_eq_mul, ← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [min_eq_left ha.le, Fa_eq h hn ha]
  · refine ⟨∅, {(0, 0, 0)}, fun _ _ => 1, fun _ _ => 1, fun _ => 1, empty_subset _, ?_, fun r => ?_, fun r => ?_, fun r => ?_, fun n hn => ?_⟩
    · rw [min_eq_right ha]; rfl
    · simp
    · rw [min_eq_right ha, dw_eq, if_pos rfl, pow_zero, mul_one, Nat.cast_one]
      exact (umean_mono fun v => frZ_le_one M l r v).trans_eq (umean_const _ 1)
    · norm_num
    · rw [min_eq_right ha, Fa8]; simp [facS]

/-- Slot `x` of a packed sum over outcomes. -/
theorem slot1 {Ω : Type} [Fintype Ω] (f H : Ω → ℕ) {W s x : ℕ} (hH : ∀ o, H o ≤ s) (hf : ∑ o, f o < 2 ^ W) (hx : x ≤ s) :
    slot W (∑ o, f o * (2 ^ W) ^ H o) x = ∑ o, if H o = x then f o else 0 := by
  have e : ∑ o, f o * (2 ^ W) ^ H o = pack W (s + 1) fun i => ∑ o, if H o = i then f o else 0 := by
    unfold pack
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.lt_succ_of_le (hH o)))]
  rw [e, slot_pack (fun i _ => lt_of_le_of_lt (sum_le_sum fun o _ => by split_ifs <;> simp) hf) (by omega)]

/-- What the check says. -/
theorem tjC_spec {W q : ℕ} {TJ : List (List ℕ)} (h : tjC W q TJ = true) : PNok (2 ^ W) ∧ ∀ a b s x, a ≤ b → b ≤ 8 → a + b ≤ s → s ≤ q → x ≤ s → a + x ≠ 0 →
    slot W (zT (2 ^ W) q a b s) x * 2 ^ 40 ≤ 47 ^ dw a * (47 ^ dw b * 8 ^ s) * slot 192 (nth 0 (nth [] TJ s) x) (pos2 s a b) := by
  unfold tjC at h
  rw [fn_eq, fn2_eq, fn3_eq, fn2_eq, fn2_eq] at h
  have h' := (Bool.cond_false_right _ _).symm.trans h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h'
  refine ⟨fun n hn a ha => ?_, fun a b s x hab hb hs hq hx hax => ?_⟩
  · have h3 := al_iff h1 n hn
    rw [fn1_eq, fn1_eq] at h3
    exact Nat.le_of_ble_eq_true (al_iff h3 a ha)
  · rw [fn2_eq, fn3_eq, fn2_eq, fn2_eq] at h2
    have h3 := al_iff (al_iff h2 a (by omega)) b (by omega)
    rw [cond_ble, if_pos hab] at h3
    unfold tcp at h3
    rw [fn1_eq, fn1_eq] at h3
    have h4 := al_iff h3 s (Nat.lt_succ_of_le hq)
    rw [cond_ble, if_pos (show Nat.add a b ≤ s from hs), fn1_eq, fn_eq, fn_eq, fn_eq] at h4
    unfold tcx at h4
    rw [fn_eq] at h4
    have h5 := al_iff h4 x (Nat.lt_succ_of_le hx)
    rw [cond_beq, if_neg (show ¬ Nat.add a x = 0 from hax)] at h5
    exact Nat.le_of_ble_eq_true h5

/-- The program computes the joint sum. -/
theorem zT_eq {X q a b s : ℕ} (hs : Fintype.card Z = s) (hq : s ≤ q) {M M' : Finset Z} (hM : Disjoint M M') (l : Leaf) (hMa : M.card = dg a) (hMb : M'.card = dg b)
    {P P' : Finset (ℕ × ℕ × ℕ)} {κ κ' : ℕ × ℕ × ℕ → Finset (Fin 3) → ℤ} {w w' : ℕ × ℕ × ℕ → Fin 4 → ℕ} {f f' : (Z → Leaf) → ℕ}
    (hf : ∀ r, (f r : ℤ) = ∑ p ∈ P, κ p (opn l r) * ∏ i ∈ M, (w p (cls l (r i)) : ℤ))
    (hf' : ∀ r, (f' r : ℤ) = ∑ p ∈ P', κ' p (opn l r) * ∏ i ∈ M', (w' p (cls l (r i)) : ℤ))
    (hF : ∀ n < 240, (Fa X n a : ℤ) = facS P κ w X M.card (Sb (n / 30)) (n % 30 / 6) (n % 6 / 2) (n % 2))
    (hF' : ∀ n < 240, (Fa X n b : ℤ) = facS P' κ' w' X M'.card (Sb (n / 30)) (n % 30 / 6) (n % 6 / 2) (n % 2)) :
    zT X q a b s = ∑ r : Z → Leaf, f r * f' r * X ^ (univ.filter fun i => r i = l).card := by
  have j := joint P P' κ κ' w w' M M' hM l (X : ℤ)
  simp_rw [← hf, ← hf'] at j
  rw [sum_Sb, ← sum240 fun S i j k => eC (Sb S) i j k * (facS P κ w X M.card (Sb S) i j k * facS P' κ' w' X M'.card (Sb S) i j k *
    lin4 i j k (fun c => if c = 3 then (X : ℤ) else 1) ^ (Fintype.card Z - M.card - M'.card)), hs, hMa, hMb] at j
  have e : (∑ r : Z → Leaf, (f r : ℤ) * f' r * (X : ℤ) ^ (univ.filter fun i => r i = l).card) =
      ((tS (tG (TLg X) a b 1) (get [] (tpw X q) (s - dg a - dg b)) : ℕ) : ℤ) - (tS (tG (TLg X) a b 2) (get [] (tpw X q) (s - dg a - dg b)) : ℕ) := by
    rw [j, tS_eq _ _ _ _ _ _ (by omega), tS_eq _ _ _ _ _ _ (by omega), Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    have t := tc_chk n hn
    rw [← get_eq, ← get_eq] at t
    rw [← hMa, ← hMb, ← hF n hn, ← hF' n hn, ← t, hMa, hMb, show get 0 (trc (APg X 1) (APg X 2) n) 1 = get 0 TCP n from rfl,
      show get 0 (trc (APg X 1) (APg X 2) n) 2 = get 0 TCN n from rfl]
    have l4 : lin4 (n % 30 / 6) (n % 6 / 2) (n % 2) (fun c => if c = 3 then (X : ℤ) else 1) = ((X + (7 - tms n) : ℕ) : ℤ) := by
      have : 7 - tms n = (4 - n % 30 / 6) + (2 - n % 6 / 2) + (1 - n % 2) := by
        unfold tms; simp only [Nat.add_eq, ndv, nmd]; omega
      rw [this]
      unfold lin4
      simp only [Nat.cast_add, if_true, mul_one, show ((0 : Fin 4) = 3) = False by simp, show ((1 : Fin 4) = 3) = False by simp, show ((2 : Fin 4) = 3) = False by simp, if_false]
      ring
    rw [l4]
    push_cast; ring
  unfold zT
  simp only [Nat.sub_eq]
  have e' : ((∑ r : Z → Leaf, f r * f' r * X ^ (univ.filter fun i => r i = l).card : ℕ) : ℤ) = _ := Eq.trans (by push_cast; rfl) e
  omega

/-- The law for `M` with the smaller load. -/
theorem tj_le {W q : ℕ} {TJ : List (List ℕ)} (hW : 8 ^ q * (47 ^ 8 * 47 ^ 8) < 2 ^ W) (hc : tjC W q TJ = true) (M M' : Finset Z) (l : Leaf) (x : ℕ)
    (hM : Disjoint M M') (hZ : Fintype.card Z ≤ q) (hx : x ≤ Fintype.card Z) (hab : min M.card 8 ≤ min M'.card 8) :
    (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x then
      (umean (M → Wd) fun v => frZ M l r v) * (umean (M' → Wd) fun v => frZ M' l r v) else 0) ≤
      (slot 192 (nth 0 (nth [] TJ (Fintype.card Z)) x) (pos2 (Fintype.card Z) M.card M'.card) : ℕ) / 2 ^ 40 := by
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card Z = s := ⟨_, rfl⟩
  have hMs : M.card + M'.card ≤ s := by rw [← hs, ← card_union_of_disjoint hM]; exact card_le_univ _
  rw [hs] at hZ hx ⊢
  have cL : Fintype.card (Z → Leaf) = 8 ^ s := by rw [Fintype.card_fun, Fintype.card_fin, hs]
  have m0 : ∀ (N : Finset Z) (r : Z → Leaf), 0 ≤ umean (N → Wd) fun v => frZ N l r v := fun N r => by
    unfold umean; exact div_nonneg (sum_nonneg fun v _ => frZ_nonneg N l r v) (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  by_cases hax : min M.card 8 + x = 0
  · refine le_trans (le_of_eq ?_) (Nat.cast_nonneg _)
    rw [mul_eq_zero]; left
    rw [umean, sum_eq_zero fun r _ => ?_, zero_div]
    split_ifs with h
    · rw [mul_eq_zero]; left
      rw [umean, sum_eq_zero fun v _ => ?_, zero_div]
      refine frZ_zero M l r v ?_
      rintro (h' | ⟨i, hi⟩)
      · have := card_pos.mpr h'; omega
      · have : 0 < (univ.filter fun i => r i = l).card := card_pos.mpr ⟨i, by simpa using hi⟩
        omega
    · rfl
  obtain ⟨pn, sp⟩ := tjC_spec hc
  have spec := sp (min M.card 8) (min M'.card 8) s x hab (min_le_right _ _) (by omega) hZ hx hax
  obtain ⟨N, P, κ, w, f, n1, n2, n3, n4, n5, n6⟩ := own_fac pn M l
  obtain ⟨N', P', κ', w', f', k1, k2, k3, k4, k5, k6⟩ := own_fac pn M' l
  have hp : pos2 s (min M.card 8) (min M'.card 8) = pos2 s M.card M'.card := by unfold pos2; simp only [min_assoc, min_self]
  rw [hp, zT_eq hs hZ (disjoint_of_subset_left n1 (disjoint_of_subset_right k1 hM)) l n2 k2 n3 k3 n6 k6,
    slot1 (fun r => f r * f' r) (fun r => (univ.filter fun i => r i = l).card) (fun r => hs ▸ card_le_univ _) ?_ hx] at spec
  swap
  · refine lt_of_le_of_lt ((sum_le_sum fun r _ => Nat.mul_le_mul (n5 r) (k5 r)).trans ?_) hW
    rw [sum_const, card_univ, cL, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hZ)
  generalize dw (min M.card 8) = da at *
  generalize dw (min M'.card 8) = db at *
  have spec' := (Nat.cast_le (α := ℚ)).mpr spec
  push_cast at spec'
  have main : (umean (Z → Leaf) fun r => if (univ.filter fun i => r i = l).card = x then
      (umean (M → Wd) fun v => frZ M l r v) * (umean (M' → Wd) fun v => frZ M' l r v) else 0) * (47 ^ da * (47 ^ db * 8 ^ s)) ≤
      ∑ r : Z → Leaf, if (univ.filter fun i => r i = l).card = x then (f r : ℚ) * f' r else 0 := by
    rw [umean, cL]
    push_cast
    rw [show ((47 : ℚ) ^ da * (47 ^ db * 8 ^ s)) = 8 ^ s * (47 ^ da * 47 ^ db) by ring, ← mul_assoc, div_mul_cancel₀ _ (by positivity), sum_mul]
    refine sum_le_sum fun r _ => ?_
    split_ifs
    · rw [mul_mul_mul_comm]
      exact mul_le_mul (n4 r) (k4 r) (mul_nonneg (m0 M' r) (by positivity)) (Nat.cast_nonneg _)
    · rw [zero_mul]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℚ) < 47 ^ da * (47 ^ db * 8 ^ s))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right main (by positivity : (0 : ℚ) ≤ 2 ^ 40)).trans ?_)
  · exact le_of_eq (by ring)
  · exact spec'

/-- **The joint law of two owners holds for the literal `TJ`** if the closed check passes. -/
theorem tj_ok {W q : ℕ} {TJ : List (List ℕ)} (hW : 8 ^ q * (47 ^ 8 * 47 ^ 8) < 2 ^ W) (hc : tjC W q TJ = true) : TJOK q (tjQ TJ) := by
  intro Z _ _ M M' l x hM hZ hx
  have hMs : M.card + M'.card ≤ Fintype.card Z := by rw [← card_union_of_disjoint hM]; exact card_le_univ _
  unfold tjQ
  rw [show M.card + M'.card + (Fintype.card Z - M.card - M'.card) = Fintype.card Z by omega]
  rcases le_total (min M.card 8) (min M'.card 8) with h | h
  · exact tj_le hW hc M M' l x hM hZ hx h
  · have := tj_le hW hc M' M l x hM.symm hZ hx h
    have hp : pos2 (Fintype.card Z) M'.card M.card = pos2 (Fintype.card Z) M.card M'.card := by unfold pos2; rw [min_comm, max_comm]
    rw [hp] at this
    simpa only [mul_comm] using this
end
end P512S
