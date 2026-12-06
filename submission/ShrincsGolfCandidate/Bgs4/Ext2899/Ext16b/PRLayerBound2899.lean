import ShrincsGolfCandidate.Bgs4.Codebook
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# EXT-16B · `PRLayerBound2899`: the exact per-layer counter-search failure bound `(1 - p_l)^{R_l} ≤ 2^-30` (`bgs9l5-2883`)

For HT layer `l` (`0 ≤ l < 4`, `htHeight = [9,9,10,9]`, `htN = [512,512,1024,418]`, `htL = [20,20,22,22]`,
`htW = [65,65,43,43]`, `htV = [521,521,402,402]`, `PR_BITS = 30`) the signer's counter search queries `H_wots` at
`R_l = htRadix l` counters and fails iff every answer is rejected by `decodeHWots l`.  On a uniform 256-bit answer
the acceptance probability is **exactly** (EXT-6 `card_decodeHWots_some`, `474 · N_HTX l · 2^120` accepted answers)

  `p_l = 474 · N_HTX l / 2^136`,  `1 - p_l = rejCount l / 2^256`,  `rejCount l = 2^256 - 474 · N_HTX l · 2^120`.

| `l` | `(htN, htL, htW, htV)` | `N_HTX l` | `R_l` |
|---|---|---|---|
| 0, 1 | `(512, 20, 65, 521)` | `3163201056764455851279095795159280` | `1208151` |
| 2 | `(1024, 22, 43, 402)` | `3361878186677697584292042842708536` | `1136753` |
| 3 | `(418, 22, 43, 402)` | `3361878186677697584292042842708536` | `1136753` |

`layer_fail_le` proves `(1 - p_l)^{R_l} ≤ 2^-30` (`PR_BITS = 30`) for each of the four layers separately, with no
rounding of `p_l` or `R_l`: `1 - p ≤ e^{-p}` (`Real.add_one_le_exp`, exact), so `(1 - p_l)^{R_l} ≤ e^{-p_l R_l}`, and
`p_l R_l ≥ 30 · 0.6931471808 > 30 · log 2` (`Real.log_two_lt_d9`) is an exact rational inequality (`norm_num`).
The rational margins `p_l R_l - 30 · 0.6931471808` are `≈ 1.102·10^-5` (layers 0, 1) and `≈ 1.426·10^-5`
(layers 2, 3).  The exact failure probabilities are `2^-30.000274093` (layers 0, 1) and `2^-30.000294976`
(layers 2, 3).
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b

open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook

/-- Accepted `decodeHWots l` answers (`card_decodeHWots_some`). -/
def accCount (l : ℕ) : ℕ := WOTS_HIT_K * N_HTX l * 2 ^ 120

/-- Rejected `decodeHWots l` answers. -/
def rejCount (l : ℕ) : ℕ := 2 ^ 256 - accCount l

/-- Exact per-query acceptance probability of `decodeHWots l` on a uniform answer. -/
noncomputable def pAcc (l : ℕ) : ℝ := ((WOTS_HIT_K * N_HTX l : ℕ) : ℝ) / 2 ^ 136

theorem accCount_le (l : ℕ) (hl : l < 4) : accCount l ≤ 2 ^ 256 := by
  interval_cases l <;> simp only [accCount, N_HTX, N_HTX_0, N_HTX_2, N_HTX_3, WOTS_HIT_K] <;> norm_num

theorem card_decodeHWotsTarget_none (l c : ℕ) (hc : c < htCarryT l) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHWotsTarget l c a = none)).card = rejCount l := by
  have h1 := card_decodeHWotsTarget_some l c hc
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitVec 256)))
    (fun a => (decodeHWotsTarget l c a).isSome = true)
  have h3 : (Finset.univ.filter (fun a : BitVec 256 => ¬ (decodeHWotsTarget l c a).isSome = true)) =
      Finset.univ.filter (fun a : BitVec 256 => decodeHWotsTarget l c a = none) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none]
  rw [h3, Finset.card_univ, card_bitVec_any, h1] at h2
  unfold rejCount accCount
  omega

theorem card_decodeHWots0_none (l : ℕ) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHWotsTarget l 0 a = none)).card = rejCount l :=
  card_decodeHWotsTarget_none l 0 (htCarryT_pos l)

theorem one_sub_pAcc (l : ℕ) (hl : l < 4) : 1 - pAcc l = (rejCount l : ℝ) / 2 ^ 256 := by
  unfold rejCount pAcc
  rw [Nat.cast_sub (accCount_le l hl)]
  unfold accCount
  push_cast
  field_simp
  ring

theorem pAcc_nonneg (l : ℕ) : 0 ≤ pAcc l := by unfold pAcc; positivity

theorem pAcc_le_one (l : ℕ) (hl : l < 4) : pAcc l ≤ 1 := by
  have h := one_sub_pAcc l hl
  have : (0 : ℝ) ≤ (rejCount l : ℝ) / 2 ^ 256 := by positivity
  linarith

theorem pAcc_le_tenth (l : ℕ) (hl : l < 4) : pAcc l ≤ 1 / 10 := by
  interval_cases l <;>
    simp only [pAcc, N_HTX, N_HTX_0, N_HTX_2, N_HTX_3, WOTS_HIT_K] <;> norm_num

/-- Second-order exponential bound `1 - q ≤ exp(-(q + q^2 / 2))` for `0 ≤ q ≤ 1 / 10`. -/
theorem one_sub_le_exp_neg_quad {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 10) :
    1 - q ≤ Real.exp (-(q + q ^ 2 / 2)) := by
  set x : ℝ := q + q ^ 2 / 2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; dsimp only [x]; nlinarith
  have hbd := Real.exp_bound hx1 (n := 3) (by decide)
  have hsum : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg hx0] at hbd
  have hexp_le : Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 * (2 / 9) := by
    have hupper := (abs_sub_le_iff.mp hbd).1
    norm_num [Nat.factorial] at hupper
    linarith
  have hpoly : (1 - q) * (1 + x + x ^ 2 / 2 + x ^ 3 * (2 / 9)) ≤ 1 := by
    have hq2 : 0 ≤ q ^ 2 := by positivity
    have hq3 : 0 ≤ q ^ 3 := by positivity
    have hid : 1 - (1 - q) * (1 + x + x ^ 2 / 2 + x ^ 3 * (2 / 9)) =
        q ^ 3 * (5 / 18 + 19 / 72 * q + 7 / 24 * q ^ 2 + 5 / 36 * q ^ 3 + 1 / 36 * q ^ 4) := by
      dsimp only [x]; ring
    have hinner : 0 ≤ 5 / 18 + 19 / 72 * q + 7 / 24 * q ^ 2 + 5 / 36 * q ^ 3 + 1 / 36 * q ^ 4 := by
      positivity
    nlinarith
  have hmul : (1 - q) * Real.exp x ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hexp_le (by linarith)) hpoly
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos x)]
  exact hmul

/-- The exact 2nd-order rational inequality behind the bound:
`30 · 0.6931471808 ≤ (p_l + p_l^2 / 2) · R_l` (no rounding of `p_l`, `R_l`). -/
theorem pAcc_mul_radix (l : ℕ) (hl : l < 4) :
    30 * (6931471808 / 10 ^ 10 : ℝ) ≤ (pAcc l + (pAcc l) ^ 2 / 2) * htRadix l := by
  interval_cases l <;>
    simp only [pAcc, htRadix, N_HTX, N_HTX_0, N_HTX_2, N_HTX_3, WOTS_HIT_K] <;> norm_num

/-- `e^{-30 log 2} = 2^-30`. -/
theorem exp_neg_thirty_log_two : Real.exp (-(30 * Real.log 2)) = ((2 : ℝ) ^ 30)⁻¹ := by
  rw [Real.exp_neg]
  congr 1
  have h : (30 : ℝ) * Real.log 2 = ((30 : ℕ) : ℝ) * Real.log 2 := by norm_num
  rw [h, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- **Per-layer failure bound.**  The layer-`l` counter search (all `R_l = htRadix l` answers rejected) fails with
probability `(1 - p_l)^{R_l} ≤ 2^-30`, for each of the four layers. -/
theorem layer_fail_le (l : ℕ) (hl : l < 4) : (1 - pAcc l) ^ htRadix l ≤ ((2 : ℝ) ^ 30)⁻¹ := by
  have hp0 := pAcc_nonneg l
  have hp1 := pAcc_le_one l hl
  have hp10 := pAcc_le_tenth l hl
  have hexp : 1 - pAcc l ≤ Real.exp (-(pAcc l + (pAcc l) ^ 2 / 2)) :=
    one_sub_le_exp_neg_quad hp0 hp10
  have h1 : (1 - pAcc l) ^ htRadix l ≤ Real.exp (-(pAcc l + (pAcc l) ^ 2 / 2)) ^ htRadix l :=
    pow_le_pow_left₀ (by linarith) hexp _
  have h2 : Real.exp (-(pAcc l + (pAcc l) ^ 2 / 2)) ^ htRadix l =
      Real.exp (-((pAcc l + (pAcc l) ^ 2 / 2) * htRadix l)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-((pAcc l + (pAcc l) ^ 2 / 2) * htRadix l)) ≤ Real.exp (-(30 * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_two_lt_d9
    have hpr := pAcc_mul_radix l hl
    norm_num at hlog hpr ⊢
    linarith
  calc (1 - pAcc l) ^ htRadix l ≤ Real.exp (-(pAcc l + (pAcc l) ^ 2 / 2)) ^ htRadix l := h1
    _ = Real.exp (-((pAcc l + (pAcc l) ^ 2 / 2) * htRadix l)) := h2
    _ ≤ Real.exp (-(30 * Real.log 2)) := h3
    _ = ((2 : ℝ) ^ 30)⁻¹ := exp_neg_thirty_log_two

/-- The same bound on the counting form `(rejCount l / 2^256)^{R_l} ≤ 2^-30`. -/
theorem rej_ratio_pow_le (l : ℕ) (hl : l < 4) :
    ((rejCount l : ℝ) / 2 ^ 256) ^ htRadix l ≤ ((2 : ℝ) ^ 30)⁻¹ := by
  rw [← one_sub_pAcc l hl]; exact layer_fail_le l hl

theorem rejCount_le (l : ℕ) : rejCount l ≤ 2 ^ 256 := Nat.sub_le _ _

theorem prBits_eq : PR_BITS = 30 := rfl

theorem layer_fail_le_prBits (l : ℕ) (hl : l < 4) : (1 - pAcc l) ^ htRadix l ≤ ((2 : ℝ) ^ PR_BITS)⁻¹ := by
  rw [prBits_eq]; exact layer_fail_le l hl

theorem rej_ratio_pow_le_prBits (l : ℕ) (hl : l < 4) :
    ((rejCount l : ℝ) / 2 ^ 256) ^ htRadix l ≤ ((2 : ℝ) ^ PR_BITS)⁻¹ := by
  rw [prBits_eq]; exact rej_ratio_pow_le l hl

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b

#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.accCount_le
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.card_decodeHWotsTarget_none
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.card_decodeHWots0_none
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.one_sub_pAcc
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.pAcc_mul_radix
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.layer_fail_le
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.rej_ratio_pow_le
#print axioms ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b.rej_ratio_pow_le_prBits
