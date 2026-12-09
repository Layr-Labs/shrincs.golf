import ShrincsGolfCandidate.S2795.Infra
import ShrincsGolfCandidate.S2795.Sheet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Signing moment: the numbers of `Sheet.lean` as bounds on powers of `zSign` (`BudVNum.lean`) -/

set_option exponentiation.threshold 100000

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Budgets
open scoped ENNReal

/-- A rational as an extended nonnegative real. -/
noncomputable def qE (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)

theorem qE_mono {a b : ℚ} (h : a ≤ b) : qE a ≤ qE b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem qE_mul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : qE (a * b) = qE a * qE b := by
  rw [qE, Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]; rfl
theorem qE_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : qE (a + b) = qE a + qE b := by
  rw [qE, Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]; rfl
theorem qE_pow {a : ℚ} (ha : 0 ≤ a) (n : Nat) : qE (a ^ n) = qE a ^ n := by
  rw [qE, Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]; rfl
@[simp] theorem qE_one : qE 1 = 1 := by simp [qE]
@[simp] theorem qE_nat (n : Nat) : qE n = n := by simp [qE]
theorem qE_div (a : Nat) {b : Nat} (hb : 0 < b) : qE ((a : ℚ) / b) = (a : ℝ≥0∞) / b := by
  rw [qE, Rat.cast_div, ENNReal.ofReal_div_of_pos (by exact_mod_cast hb)]; simp

/-! ### Powers of `zSign` -/

theorem pow_grid (G n ip fa sn sd : Nat) (hG : 0 < G) (hsd : 0 < sd) (hexp : 16 * n * G ≤ (G * ip + fa) * BUDGET_SIGN)
    (hroot : 2 ^ fa * sd ^ G ≤ sn ^ G) : zSign ^ n ≤ ENNReal.ofReal (((sn : ℝ) / (sd : ℝ)) * 2 ^ ip) := by
  have hsdR : (0 : ℝ) < sd := by exact_mod_cast hsd
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  have hs0 : (0 : ℝ) ≤ (sn : ℝ) / (sd : ℝ) := by positivity
  have h1 : zSign ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n)) := by
    rw [zSign_eq_ofReal, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h1]
  apply ENNReal.ofReal_le_ofReal
  have hrootR : (2 : ℝ) ^ fa ≤ ((sn : ℝ) / (sd : ℝ)) ^ G := by
    rw [div_pow, le_div_iff₀ (pow_pos hsdR G)]
    exact_mod_cast hroot
  have hfrac : (2 : ℝ) ^ ((fa : ℝ) / G) ≤ (sn : ℝ) / (sd : ℝ) := by
    have hx : 0 ≤ (2 : ℝ) ^ ((fa : ℝ) / G) := by positivity
    rw [← pow_le_pow_iff_left₀ hx hs0 hG.ne', ← Real.rpow_natCast ((2 : ℝ) ^ ((fa : ℝ) / G)) G, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ hGR.ne', Real.rpow_natCast]
    exact hrootR
  calc (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n) ≤ (2 : ℝ) ^ ((ip : ℝ) + (fa : ℝ) / G) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hc : ((16 * n * G : ℕ) : ℝ) ≤ (((G * ip + fa) * BUDGET_SIGN : ℕ) : ℝ) := by exact_mod_cast hexp
        have hB : (0 : ℝ) < BUDGET_SIGN := by unfold BUDGET_SIGN; norm_num
        push_cast at hc
        rw [div_mul_eq_mul_div, div_le_iff₀ hB, ← mul_le_mul_iff_left₀ hGR]
        have e : ((ip : ℝ) + (fa : ℝ) / G) * BUDGET_SIGN * G = (G * ip + fa) * BUDGET_SIGN := by field_simp
        rw [e]; exact hc
    _ = (2 : ℝ) ^ ip * (2 : ℝ) ^ ((fa : ℝ) / G) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ip * ((sn : ℝ) / (sd : ℝ)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = ((sn : ℝ) / (sd : ℝ)) * 2 ^ ip := mul_comm _ _

/-- Row `i` of the sheet's table bounds the power it is made for. -/
theorem row_le {i n : Nat} (hi : i < 15) (hn : (Sheet.ws.map (·.1)).getD i 0 = n) : zSign ^ n ≤ qE (Sheet.z i) := by
  have hl : i < Sheet.ws.length := hi
  have h := List.all_eq_true.mp Sheet.ws_ok (Sheet.ws.getD i (0, 0, 0, 0)) (by
    rw [← List.getElem_eq_getD (h := hl)]; exact List.getElem_mem hl)
  have hn' : (Sheet.ws.getD i (0, 0, 0, 0)).1 = n := by
    have k : ∀ i < 15, (Sheet.ws.getD i (0, 0, 0, 0)).1 = (Sheet.ws.map (·.1)).getD i 0 := by decide +kernel
    exact (k i hi).trans hn
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have key := pow_grid (2 ^ 14) _ _ _ _ (10 ^ 12) (by norm_num) (by norm_num) h1 h2
  rw [hn'] at key
  refine key.trans (le_of_eq ?_)
  rw [qE, Sheet.z]
  norm_num

theorem zSign_le : zSign ≤ qE Sheet.ZR := by
  rw [zSign_eq_ofReal]
  apply ENNReal.ofReal_le_ofReal
  have hlog : Real.log 2 < 693147181 / 1000000000 := lt_trans Real.log_two_lt_d9 (by norm_num)
  set x : ℝ := (16 : ℝ) / BUDGET_SIGN * Real.log 2 with hx
  set t : ℝ := 16 * 693147181 / (3744996 * 10 ^ 9) with ht
  have hx0 : 0 ≤ x := by positivity
  have hxt : x ≤ t := by
    have h1 : (16 : ℝ) / BUDGET_SIGN * Real.log 2 ≤ (16 : ℝ) / BUDGET_SIGN * (693147181 / 1000000000) :=
      mul_le_mul_of_nonneg_left hlog.le (by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [ht]; unfold BUDGET_SIGN; norm_num
  have hs : x ≤ 1 / 1000 := hxt.trans (by rw [ht]; norm_num)
  have hpow : (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN) = Real.exp x := by rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hpow]
  have h3 := Real.exp_bound' hx0 (hs.trans (by norm_num)) (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h3
  norm_num at h3
  have h4 : Real.exp x ≤ 1 + t + t ^ 2 := by nlinarith [sq_nonneg x]
  have hz : ((1 + 16 * 693147181 / (3744996 * 10 ^ 9) + (16 * 693147181 / (3744996 * 10 ^ 9)) ^ 2 : ℚ) : ℝ) ≤ ((Sheet.ZR : ℚ) : ℝ) := by
    exact_mod_cast Sheet.zr_ok
  push_cast at hz
  exact h4.trans hz

/-! ### Counter search -/

theorem one_sub_le {q : ℝ} (hq : 0 ≤ q) : 1 - q ≤ Real.exp (-(q + q ^ 2 / 2)) := by
  let f : ℝ → ℝ := fun x => (1 - x) * Real.exp (x + x ^ 2 / 2)
  have hderiv : ∀ x : ℝ, HasDerivAt f (-(x ^ 2) * Real.exp (x + x ^ 2 / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) x := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ => t + t ^ 2 / 2) (1 + ((2 : ℕ) * x ^ (2 - 1)) / 2) x :=
      (hasDerivAt_id x).add ((hasDerivAt_pow 2 x).div_const 2)
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (t + t ^ 2 / 2)) (Real.exp (x + x ^ 2 / 2) * (1 + x)) x := by
      convert h2.exp using 1
      norm_num
    have hm : HasDerivAt f ((0 - 1) * Real.exp (x + x ^ 2 / 2) + (1 - x) * (Real.exp (x + x ^ 2 / 2) * (1 + x))) x := h1.mul h3
    convert hm using 1; ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hderiv x).deriv]
      have hexp : 0 ≤ Real.exp (x + x ^ 2 / 2) := (Real.exp_pos _).le
      nlinarith [sq_nonneg x]
  have hle : f q ≤ f 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hq) hq
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(q + q ^ 2 / 2))).le
  simp only [f, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

theorem one_sub_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n K : Nat} (h : (K : ℝ) * 0.6931471808 ≤ (q + q ^ 2 / 2) * n) :
    (1 - q) ^ n ≤ ((1 : ℝ) / 2) ^ K := by
  have h2 : (1 - q) ^ n ≤ Real.exp (-(q + q ^ 2 / 2)) ^ n := pow_le_pow_left₀ (by linarith) (one_sub_le hq0) n
  have h3 : Real.exp (-(q + q ^ 2 / 2)) ^ n = Real.exp (-((q + q ^ 2 / 2) * n)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : Real.exp (-((q + q ^ 2 / 2) * n)) ≤ Real.exp (-((K : ℝ) * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have : (K : ℝ) * Real.log 2 ≤ (K : ℝ) * 0.6931471808 := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg K)
    linarith
  have h5 : Real.exp (-((K : ℝ) * Real.log 2)) = ((1 : ℝ) / 2) ^ K := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
  exact h2.trans (h3.le.trans (h4.trans h5.le))

/-- Share of counter answers that the signer takes. -/
def hit (l : Nat) : ℚ := (K_HIT_144 * N_SKIP l : Nat) / 2 ^ 144

theorem hit_nn (l : Nat) : 0 ≤ hit l := by unfold hit; positivity
theorem hit_le {l : Nat} (hl : l < 4) : hit l ≤ 1 := by
  revert l; decide +kernel

theorem search_ok {l : Nat} (hl : l < 4) : zSign * (qE (hit l) + qE (1 - hit l) * qE (Sheet.Sr l)) ≤ qE (Sheet.Sr l) := by
  have h := (Sheet.Sr_ok l hl).2
  have e : ((Sheet.KH * Sheet.NS l : Nat) : ℚ) / 2 ^ 144 = hit l := rfl
  simp only [e] at h
  have hZ : 0 ≤ Sheet.ZR := by unfold Sheet.ZR; norm_num
  have hS : 0 ≤ Sheet.Sr l := by revert l; decide +kernel
  have h1 := sub_nonneg.mpr (hit_le hl)
  refine (mul_le_mul' zSign_le le_rfl).trans ?_
  rw [← qE_mul h1, ← qE_add (hit_nn l) (mul_nonneg h1 hS), ← qE_mul hZ]
  exact qE_mono (by linarith)

theorem miss_pow {l : Nat} (hl : l < 4) : qE (1 - hit l) ^ htMaxCtr l ≤ qE (1 / 2 ^ htB l) := by
  rw [← qE_pow (sub_nonneg.mpr (hit_le hl))]
  apply ENNReal.ofReal_le_ofReal
  have h := Sheet.caps l hl
  have h0 : (0 : ℝ) ≤ (hit l : ℝ) := by exact_mod_cast hit_nn l
  have h1 : (hit l : ℝ) ≤ 1 := by exact_mod_cast hit_le hl
  push_cast
  rw [← one_div_pow]
  refine one_sub_pow_le h0 h1 ?_
  have hR : 2 * (htB l : ℝ) * 6931471808 * ((2 : ℝ) ^ 144) ^ 2 ≤
      (2 * ((K_HIT_144 * N_SKIP l : Nat) : ℝ) * 2 ^ 144 + ((K_HIT_144 * N_SKIP l : Nat) : ℝ) ^ 2) * (htMaxCtr l : ℝ) * 10000000000 := by
    exact_mod_cast h
  have e : (hit l : ℝ) = ((K_HIT_144 * N_SKIP l : Nat) : ℝ) / 2 ^ 144 := by unfold hit; push_cast; rfl
  rw [e]
  generalize K_HIT_144 * N_SKIP l = B at hR ⊢
  have hA : (0 : ℝ) < 2 ^ 144 := by positivity
  generalize (2 : ℝ) ^ 144 = A at hR hA ⊢
  have e2 : ((B : ℝ) / A + ((B : ℝ) / A) ^ 2 / 2) * htMaxCtr l = ((2 * B * A + B ^ 2) * htMaxCtr l) / (2 * A ^ 2) := by field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  nlinarith

/-- Compressions of a sibling leaf with its group; of the rest of the tree, or of the opening in layer 3. -/
def sibC (l : Nat) : Nat := if l = 3 then 0 else htL l * (htW l - 1) + 6 + 5
def restC (l : Nat) : Nat := if l = 3 then 540 else Sheet.tree l - sibC l

theorem sib_nn : ∀ l < 4, 0 ≤ Sheet.sib l ∧ 0 ≤ Sheet.zT l ∧ 0 ≤ Sheet.zC l ∧ 0 ≤ Sheet.Sr l ∧ 0 ≤ Sheet.f l := by decide +kernel

theorem sib_le {l : Nat} (hl : l < 4) : zSign ^ sibC l ≤ qE (Sheet.sib l) := by
  interval_cases l
  · exact row_le (i := 12) (by decide) (by decide +kernel)
  · exact row_le (i := 13) (by decide) (by decide +kernel)
  · exact row_le (i := 14) (by decide) (by decide +kernel)
  · simp [sibC, Sheet.sib]

theorem tree_le {l : Nat} (hl : l < 4) : zSign ^ (sibC l + restC l) ≤ qE (Sheet.zT l) := by
  interval_cases l
  · exact row_le (i := 4) (by decide) (by decide +kernel)
  · exact row_le (i := 5) (by decide) (by decide +kernel)
  · exact row_le (i := 6) (by decide) (by decide +kernel)
  · exact row_le (i := 7) (by decide) (by decide +kernel)

theorem ctr_le {l : Nat} (hl : l < 4) : zSign ^ htMaxCtr l ≤ qE (Sheet.zC l) := by
  interval_cases l
  · exact row_le (i := 8) (by decide) (by decide +kernel)
  · exact row_le (i := 9) (by decide) (by decide +kernel)
  · exact row_le (i := 10) (by decide) (by decide +kernel)
  · exact row_le (i := 11) (by decide) (by decide +kernel)

/-- Skipped words per decoded word, at most. -/
def skq (l : Nat) : ℚ := Sheet.q l / 10 ^ 7
theorem skq_nn (l : Nat) : 0 ≤ skq l := by unfold skq; positivity

theorem fail_le {l : Nat} (hl : l < 4) :
    zSign ^ sibC l * ((zSign * qE (1 - hit l)) ^ htMaxCtr l + zSign ^ htMaxCtr l * qE (skq l) ^ (SKIP_K + 1)) ≤ qE (Sheet.f l) := by
  obtain ⟨h1, -, h3, -, -⟩ := sib_nn l hl
  have e : Sheet.f l = Sheet.sib l * Sheet.zC l * (1 / 2 ^ htB l + skq l ^ (SKIP_K + 1)) := rfl
  rw [e, qE_mul (mul_nonneg h1 h3), qE_mul h1, qE_add (by positivity) (pow_nonneg (skq_nn l) _), qE_pow (skq_nn l), mul_pow, ← mul_add, ← mul_assoc]
  exact mul_le_mul' (mul_le_mul' (sib_le hl) (ctr_le hl)) (add_le_add (miss_pow hl) le_rfl)

/-! ### One attempt -/

/-- Bound for layer `l` followed by `next` after success and `X` after failure. Layers below `L0` may meet old answers. -/
def hbRec (L0 l : Nat) (next X : ℚ) : ℚ :=
  if L0 ≤ l then Sheet.Sr l * Sheet.zT l * next + Sheet.f l * X else Sheet.zC l * (Sheet.zT l * next + Sheet.sib l * X)

def hb4 (L0 : Nat) (X : ℚ) : ℚ := hbRec L0 0 (hbRec L0 1 (hbRec L0 2 (hbRec L0 3 1 X) X) X) X

theorem hbRec_nn {L0 l : Nat} (hl : l < 4) {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ hbRec L0 l a b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sib_nn l hl
  unfold hbRec; split_ifs <;> positivity

theorem hb4_0 {X : ℚ} (hX : 0 ≤ X) : hb4 0 X ≤ Sheet.a0 + Sheet.b0 * X := by
  have e : hb4 0 X = Sheet.Sr 0 * Sheet.zT 0 * (Sheet.Sr 1 * Sheet.zT 1 * (Sheet.Sr 2 * Sheet.zT 2 * (Sheet.Sr 3 * Sheet.zT 3))) +
      (Sheet.Sr 0 * Sheet.zT 0 * (Sheet.Sr 1 * Sheet.zT 1 * (Sheet.Sr 2 * Sheet.zT 2 * Sheet.f 3 + Sheet.f 2) + Sheet.f 1) + Sheet.f 0) * X := by
    unfold hb4 hbRec
    simp only [Nat.zero_le, ↓reduceIte]
    ring
  rw [e]
  exact add_le_add Sheet.affine.1 (mul_le_mul_of_nonneg_right Sheet.affine.2.1 hX)

theorem hb4_2 {X : ℚ} (hX : 0 ≤ X) : hb4 2 X ≤ Sheet.a2 + Sheet.b2 * X := by
  have e : hb4 2 X = Sheet.zC 0 * Sheet.zT 0 * (Sheet.zC 1 * Sheet.zT 1 * (Sheet.Sr 2 * Sheet.zT 2 * (Sheet.Sr 3 * Sheet.zT 3))) +
      (Sheet.zC 0 * (Sheet.zT 0 * (Sheet.zC 1 * (Sheet.zT 1 * (Sheet.Sr 2 * Sheet.zT 2 * Sheet.f 3 + Sheet.f 2) + Sheet.sib 1)) + Sheet.sib 0)) * X := by
    unfold hb4 hbRec
    simp only [show ¬ ((2 : Nat) ≤ 0) by decide, show ¬ ((2 : Nat) ≤ 1) by decide, show (2 : Nat) ≤ 2 by decide, show (2 : Nat) ≤ 3 by decide,
      ↓reduceIte]
    ring
  rw [e]
  exact add_le_add Sheet.affine.2.2.1 (mul_le_mul_of_nonneg_right Sheet.affine.2.2.2.1 hX)

/-- Few-time part of a position with `s` shallow leaves. -/
theorem fts_le {s : Nat} (hs : s < 3) : zSign ^ Sheet.FS (2 ^ (4 + s)) ≤ qE (Sheet.z (1 + s)) := by
  refine (pow_le_pow_right₀ one_le_zSign (Nat.le_succ _)).trans ?_
  interval_cases s
  · exact row_le (i := 1) (by decide) (by decide +kernel)
  · exact row_le (i := 2) (by decide) (by decide +kernel)
  · exact row_le (i := 3) (by decide) (by decide +kernel)

theorem top_le : zSign ^ 394595 ≤ qE (Sheet.z 0 * Sheet.ZR) := by
  rw [qE_mul (by decide +kernel), pow_succ]
  exact mul_le_mul' (row_le (i := 0) (by decide) (by decide +kernel)) zSign_le

end ShrincsGolfCandidate.S2795.Budgets.SignV
