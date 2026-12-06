import ShrincsGolfCandidate.Cubic3S.Codebook
import ShrincsGolfCandidate.Lib.BudgetsInfra
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cubic3S Track S3: Exact Per-Layer Counter-Search Failure Bound `(1 - p_l)^{R_l} ≤ 2^-36` (`Sim/PRLayerBound.lean`)

For HT layer `l ∈ {0, 1, 2, 3}`, the signer's counter search queries `H_wots` at `R_l = htRadix l`
counters and fails iff every answer is rejected by `decodeHWots l`. By `Codebook.card_decodeHWots_some`,
the exact accepted count is `accCount l = N_HTX l * htFiber l`, so `p_l = accCount l / 2^256`.

Using the exact 2nd-order bound `1 - p ≤ exp(-(p + p^2 / 2))` (proved via the antitone function
`f(t) = (1 - t) * exp(t + t^2 / 2)` with `f'(t) = -t^2 * exp(t + t^2 / 2) ≤ 0`), every layer
satisfies `R_l * (p_l + p_l^2 / 2) ≥ 36 * 0.6931471808 > 36 * log 2` with margin `> 9.6 × 10^-6`,
giving `(1 - p_l)^{R_l} ≤ 2^-36 = 2^{-PR_BITS}`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Sim

open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Codebook
open ShrincsGolfCandidate.Lib.BudgetsInfra (card_bitVec_any)

/-- Accepted `decodeHWots l` answers (`Codebook.card_decodeHWots_some`). -/
def accCount (l : ℕ) : ℕ := N_HTX l * htFiber l

/-- Rejected `decodeHWots l` answers. -/
def rejCount (l : ℕ) : ℕ := 2 ^ 256 - accCount l

/-- Exact per-query acceptance probability of `decodeHWots l` on a uniform 256-bit answer. -/
noncomputable def pAcc (l : ℕ) : ℝ := (accCount l : ℝ) / 2 ^ 256

theorem accCount_le (l : ℕ) (hl : l < D_LAYERS) : accCount l ≤ 2 ^ 256 := by
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem rejCount_le (l : ℕ) : rejCount l ≤ 2 ^ 256 := Nat.sub_le _ _

theorem card_decodeHWots_none (l : ℕ) (hl : l < D_LAYERS) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHWots l a = none)).card = rejCount l := by
  have h1 := Codebook.card_decodeHWots_some l hl
  rw [Fintype.card_subtype] at h1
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

theorem one_sub_pAcc (l : ℕ) (hl : l < D_LAYERS) : 1 - pAcc l = (rejCount l : ℝ) / 2 ^ 256 := by
  unfold rejCount pAcc
  rw [Nat.cast_sub (accCount_le l hl), Nat.cast_pow, Nat.cast_ofNat]
  ring

theorem pAcc_nonneg (l : ℕ) : 0 ≤ pAcc l := by unfold pAcc; positivity

theorem pAcc_le_one (l : ℕ) (hl : l < D_LAYERS) : pAcc l ≤ 1 := by
  have h := one_sub_pAcc l hl
  have : (0 : ℝ) ≤ (rejCount l : ℝ) / 2 ^ 256 := by positivity
  linarith

/-- Exact 2nd-order exponential bound: `1 - p ≤ exp(-(p + p^2 / 2))` for all `p ≥ 0`. -/
theorem one_sub_le_exp_neg_quad {p : ℝ} (hp : 0 ≤ p) :
    1 - p ≤ Real.exp (-(p + p ^ 2 / 2)) := by
  let f : ℝ → ℝ := fun t => (1 - t) * Real.exp (t + t ^ 2 / 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-(t ^ 2) * Real.exp (t + t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + t) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (2 * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hsq' : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        convert hsq using 1; ring
      exact (hasDerivAt_id t).add hsq'
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (x + x ^ 2 / 2))
        (Real.exp (t + t ^ 2 / 2) * (1 + t)) t := h2.exp
    have hmul : HasDerivAt f ((0 - 1) * Real.exp (t + t ^ 2 / 2) + (1 - t) * (Real.exp (t + t ^ 2 / 2) * (1 + t))) t :=
      h1.mul h3
    convert hmul using 1
    ring
  have hanti : Antitone f :=
    antitone_of_deriv_nonpos (fun t => (hf_deriv t).differentiableAt) (fun t => by
      rw [(hf_deriv t).deriv]
      have hexp : 0 < Real.exp (t + t ^ 2 / 2) := Real.exp_pos _
      nlinarith [sq_nonneg t])
  have hle : f p ≤ f 0 := hanti hp
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hle
  have hmul : (1 - p) * Real.exp (p + p ^ 2 / 2) ≤ 1 := hle
  calc 1 - p = ((1 - p) * Real.exp (p + p ^ 2 / 2)) * Real.exp (-(p + p ^ 2 / 2)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(p + p ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(p + p ^ 2 / 2)) := one_mul _

/-- Exact integer inequality behind `PR_BITS = 36` across all 4 layers. -/
theorem accCount_quad_nat (l : ℕ) (hl : l < D_LAYERS) :
    PR_BITS * 6931471808 * (2 * 2 ^ 512) ≤
      (2 * accCount l * 2 ^ 256 + accCount l ^ 2) * htRadix l * 10 ^ 10 := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Exact rational inequality: `36 · 0.6931471808 ≤ (p_l + p_l^2 / 2) · R_l` for all `l < 4`. -/
theorem pAcc_quad_mul_radix (l : ℕ) (hl : l < D_LAYERS) :
    (PR_BITS : ℝ) * (6931471808 / 10 ^ 10 : ℝ) ≤ (pAcc l + pAcc l ^ 2 / 2) * htRadix l := by
  have hnat : ((PR_BITS * 6931471808 * (2 * 2 ^ 512) : ℕ) : ℝ) ≤
      (((2 * accCount l * 2 ^ 256 + accCount l ^ 2) * htRadix l * 10 ^ 10 : ℕ) : ℝ) := by
    exact_mod_cast accCount_quad_nat l hl
  have hpos : (0 : ℝ) < (2 * (2 : ℝ) ^ 512) * 10 ^ 10 := by positivity
  rw [← mul_le_mul_iff_left₀ hpos]
  have hL : (PR_BITS : ℝ) * (6931471808 / 10 ^ 10 : ℝ) * ((2 * (2 : ℝ) ^ 512) * 10 ^ 10) =
      ((PR_BITS * 6931471808 * (2 * 2 ^ 512) : ℕ) : ℝ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hR : (pAcc l + pAcc l ^ 2 / 2) * (htRadix l : ℝ) * ((2 * (2 : ℝ) ^ 512) * 10 ^ 10) =
      (((2 * accCount l * 2 ^ 256 + accCount l ^ 2) * htRadix l * 10 ^ 10 : ℕ) : ℝ) := by
    unfold pAcc
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    have h512 : (2 : ℝ) ^ 512 = ((2 : ℝ) ^ 256) ^ 2 := by rw [← pow_mul]
    rw [h512]
    have h256 : ((2 : ℝ) ^ 256) ≠ 0 := by positivity
    field_simp [h256]
  rw [hL, hR]
  exact hnat

/-- `e^{-PR_BITS · log 2} = 2^{-PR_BITS}`. -/
theorem exp_neg_prBits_log_two : Real.exp (-((PR_BITS : ℝ) * Real.log 2)) = ((2 : ℝ) ^ PR_BITS)⁻¹ := by
  rw [Real.exp_neg]
  congr 1
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- **Per-layer failure bound (`PR_BITS = 36`).** The layer-`l` counter search fails with
    probability `(1 - p_l)^{R_l} ≤ 2^-36`, for each of the four layers `l < 4`. -/
theorem layer_fail_le (l : ℕ) (hl : l < D_LAYERS) :
    (1 - pAcc l) ^ htRadix l ≤ ((2 : ℝ) ^ PR_BITS)⁻¹ := by
  have hp0 := pAcc_nonneg l
  have hp1 := pAcc_le_one l hl
  have hexp : 1 - pAcc l ≤ Real.exp (-(pAcc l + pAcc l ^ 2 / 2)) :=
    one_sub_le_exp_neg_quad hp0
  have h1 : (1 - pAcc l) ^ htRadix l ≤ Real.exp (-(pAcc l + pAcc l ^ 2 / 2)) ^ htRadix l :=
    pow_le_pow_left₀ (by linarith) hexp _
  have h2 : Real.exp (-(pAcc l + pAcc l ^ 2 / 2)) ^ htRadix l =
      Real.exp (-((pAcc l + pAcc l ^ 2 / 2) * htRadix l)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-((pAcc l + pAcc l ^ 2 / 2) * htRadix l)) ≤
      Real.exp (-((PR_BITS : ℝ) * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    have hlog := Real.log_two_lt_d9
    have hpr := pAcc_quad_mul_radix l hl
    unfold PR_BITS at hpr ⊢
    norm_num at hlog hpr ⊢
    linarith
  calc (1 - pAcc l) ^ htRadix l ≤ Real.exp (-(pAcc l + pAcc l ^ 2 / 2)) ^ htRadix l := h1
    _ = Real.exp (-((pAcc l + pAcc l ^ 2 / 2) * htRadix l)) := h2
    _ ≤ Real.exp (-((PR_BITS : ℝ) * Real.log 2)) := h3
    _ = ((2 : ℝ) ^ PR_BITS)⁻¹ := exp_neg_prBits_log_two

/-- The same bound in counting form: `(rejCount l / 2^256)^{R_l} ≤ 2^-36`. -/
theorem rej_ratio_pow_le (l : ℕ) (hl : l < D_LAYERS) :
    ((rejCount l : ℝ) / 2 ^ 256) ^ htRadix l ≤ ((2 : ℝ) ^ PR_BITS)⁻¹ := by
  rw [← one_sub_pAcc l hl]; exact layer_fail_le l hl

end ShrincsGolfCandidate.Cubic3S.Security.Sim
