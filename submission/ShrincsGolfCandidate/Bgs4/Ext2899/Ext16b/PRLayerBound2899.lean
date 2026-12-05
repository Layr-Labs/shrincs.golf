import ShrincsGolfCandidate.Bgs4.Codebook
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# V5 hypertree counter-search rejection

A uniform answer passes the layer decoder with probability
`489 * N_HTX l / 2^136`. Each counter search has 1,081,344 trials.
The exact rational estimate `p_l * R_l ≥ 30 * 0.6931471808` implies
that the probability of exhausting the search is at most `2^-30`.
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

theorem card_decodeHWots_none (l : ℕ) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHWots l a = none)).card = rejCount l := by
  have h1 := card_decodeHWots_some l
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitVec 256)))
    (fun a => (decodeHWots l a).isSome = true)
  have h3 : (Finset.univ.filter (fun a : BitVec 256 => ¬ (decodeHWots l a).isSome = true)) =
      Finset.univ.filter (fun a : BitVec 256 => decodeHWots l a = none) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none]
  rw [h3, Finset.card_univ, card_bitVec_any, h1] at h2
  unfold rejCount accCount
  omega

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

/-- The exact rational inequality behind the bound: `30 · 0.6931471808 ≤ p_l · R_l` (no rounding of `p_l`, `R_l`). -/
theorem pAcc_mul_radix (l : ℕ) (hl : l < 4) : 30 * (6931471808 / 10 ^ 10 : ℝ) ≤ pAcc l * htRadix l := by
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
  have hexp : 1 - pAcc l ≤ Real.exp (-pAcc l) := by
    have := Real.add_one_le_exp (-pAcc l); linarith
  have h1 : (1 - pAcc l) ^ htRadix l ≤ Real.exp (-pAcc l) ^ htRadix l :=
    pow_le_pow_left₀ (by linarith) hexp _
  have h2 : Real.exp (-pAcc l) ^ htRadix l = Real.exp (-(pAcc l * htRadix l)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-(pAcc l * htRadix l)) ≤ Real.exp (-(30 * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_two_lt_d9
    have hpr := pAcc_mul_radix l hl
    norm_num at hlog hpr ⊢
    linarith
  calc (1 - pAcc l) ^ htRadix l ≤ Real.exp (-pAcc l) ^ htRadix l := h1
    _ = Real.exp (-(pAcc l * htRadix l)) := h2
    _ ≤ Real.exp (-(30 * Real.log 2)) := h3
    _ = ((2 : ℝ) ^ 30)⁻¹ := exp_neg_thirty_log_two

/-- The same bound on the counting form `(rejCount l / 2^256)^{R_l} ≤ 2^-30`. -/
theorem rej_ratio_pow_le (l : ℕ) (hl : l < 4) :
    ((rejCount l : ℝ) / 2 ^ 256) ^ htRadix l ≤ ((2 : ℝ) ^ 30)⁻¹ := by
  rw [← one_sub_pAcc l hl]; exact layer_fail_le l hl

theorem rejCount_le (l : ℕ) : rejCount l ≤ 2 ^ 256 := Nat.sub_le _ _

end ShrincsGolfCandidate.Bgs4.Ext2899.Ext16b
