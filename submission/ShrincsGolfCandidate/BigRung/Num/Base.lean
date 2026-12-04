/-
Stream NUM (in PROB). Real-number forms of the per-try rejection bounds and of the moment base
`z = 2^(16/B)`, and two bounds every numeric instance uses:
* `budgetBase_le`: `z ≤ zU = 1 + (16 k / B) (u₀ - 1)` with `k = 2^17`, `u₀ = 1 + 52885 / 10^10`
  (`u₀^k ≥ 2` is one GMP comparison in the kernel; then `2^(16/B) = (2^(1/k))^(16k/B) ≤ u₀^(16k/B) ≤
  1 + (16k/B)(u₀ - 1)` by Bernoulli for exponents in `[0, 1]`); `zU - 1 = 2.96150e-6` against the exact
  `z - 1 = 2.96149e-6`;
* `geomFactor_le_ofReal`: `(1-ρ) z / (1 - ρ z) ≤ a` from the cleared rational inequality at `z = zU`;
* `pow_one_sub_le`: `(1-p)^(m t) ≤ (1 + m p)^(-t)` (Bernoulli), for the union bound.
-/
import ShrincsGolfCandidate.BigRung.Skeleton.Moment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace ShrincsGolfCandidate.BigRung.Num

open ShrincsGolf ENNReal ShrincsGolfCandidate.BigRung.Skeleton

theorem one_sub_ofReal {p : ℝ} (h0 : 0 ≤ p) : 1 - ENNReal.ofReal p = ENNReal.ofReal (1 - p) := by
  rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]

/-! ### The rates as reals -/

/-- Admissible probability of one digest try, `τ |C|^4 / 2^180`. -/
noncomputable def pD : ℝ := (ADMISSIBLE_NUM : ℝ) / (ADMISSIBLE_DEN : ℝ)

/-- Acceptance probability of one layer-digest try of layer `i`, `N_i / 2^128`. -/
noncomputable def pL (i : Fin LAYERS) : ℝ := (layerCodewords i : ℝ) / 2 ^ 128

theorem pD_nonneg : 0 ≤ pD := by unfold pD; positivity

theorem pD_le_one : pD ≤ 1 := by
  unfold pD
  rw [div_le_one (by unfold ADMISSIBLE_DEN; positivity)]
  exact_mod_cast admissible_range.2.le.trans' (Nat.le_mul_of_pos_left _ (by decide))

theorem pL_nonneg (i : Fin LAYERS) : 0 ≤ pL i := by unfold pL; positivity

theorem pL_le_one (i : Fin LAYERS) : pL i ≤ 1 := by
  unfold pL
  rw [div_le_one (by positivity)]
  have h := (layer_codewords_range i).2
  have h2 : layerCodewords i ≤ 2 ^ 128 := h.le.trans (Nat.pow_le_pow_right (by decide) (by decide))
  exact_mod_cast h2

theorem digestRejectBound_eq : digestRejectBound = ENNReal.ofReal (1 - pD) := by
  unfold digestRejectBound pD
  rw [← one_sub_ofReal (by positivity), ENNReal.ofReal_div_of_pos (by unfold ADMISSIBLE_DEN; positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem layerRejectBound_eq (i : Fin LAYERS) : layerRejectBound i = ENNReal.ofReal (1 - pL i) := by
  unfold layerRejectBound pL
  rw [← one_sub_ofReal (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-! ### The moment base -/

/-- `z` as a real: `2^(16/B)`. -/
noncomputable def zR : ℝ := (2 : ℝ) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / (BUDGET_SIGN : ℝ))

theorem budgetBase_eq : budgetBase = ENNReal.ofReal zR := by
  unfold budgetBase zR
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat]

theorem one_le_zR : 1 ≤ zR := Real.one_le_rpow (by norm_num) (by positivity)

theorem one_le_budgetBase : 1 ≤ budgetBase := by
  rw [budgetBase_eq, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal one_le_zR

/-- The rational upper bound of `z`. -/
noncomputable def zU : ℝ := 1 + (16 * 131072 / 3744996) * (52885 / 10 ^ 10)

/-- `u₀^(2^17) ≥ 2`, `u₀ = 1 + 52885/10^10`: one comparison of two 1.3-million-digit numbers. -/
theorem two_le_u0_pow : (2 : ℝ) ≤ (1 + 52885 / 10 ^ 10) ^ (131072 : ℕ) := by
  have h : 2 * (10 ^ 10) ^ 131072 ≤ (10 ^ 10 + 52885 : ℕ) ^ 131072 := by decide +kernel
  have e : (1 + 52885 / 10 ^ 10 : ℝ) = ((10 ^ 10 + 52885 : ℕ) : ℝ) / ((10 ^ 10 : ℕ) : ℝ) := by
    push_cast; field_simp; norm_num
  rw [e, div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem zR_le_zU : zR ≤ zU := by
  have hk : (2 : ℝ) ^ ((131072 : ℝ)⁻¹) ≤ 1 + 52885 / 10 ^ 10 := by
    rw [Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
    have := two_le_u0_pow
    rwa [← Real.rpow_natCast] at this
  have hexp : (COMPRESSION_TAIL_PARAMETER : ℝ) / (BUDGET_SIGN : ℝ) =
      (131072 : ℝ)⁻¹ * (16 * 131072 / 3744996) := by
    simp only [COMPRESSION_TAIL_PARAMETER, BUDGET_SIGN]
    norm_num
  unfold zR zU
  rw [hexp, Real.rpow_mul (by norm_num)]
  calc ((2 : ℝ) ^ (131072 : ℝ)⁻¹) ^ ((16 * 131072 / 3744996 : ℝ))
      ≤ (1 + 52885 / 10 ^ 10 : ℝ) ^ ((16 * 131072 / 3744996 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hk (by norm_num)
    _ ≤ _ := rpow_one_add_le_one_add_mul_self (by norm_num) (by norm_num) (by norm_num)

/-! ### One loop factor -/

/-- The untruncated loop factor is below `a` when the cleared inequality holds at the upper bound `u` of
`z`. -/
theorem geomFactor_le_ofReal {p z u a : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hz : 1 ≤ z) (hzu : z ≤ u)
    (ha0 : 0 ≤ a) (ha : p * u ≤ a * (1 - (1 - p) * u)) :
    geomFactor (ENNReal.ofReal (1 - p)) (ENNReal.ofReal z) ≤ ENNReal.ofReal a := by
  have hq : 0 ≤ 1 - p := by linarith
  have hdz : (1 - p) * z ≤ (1 - p) * u := mul_le_mul_of_nonneg_left hzu hq
  have hz0 : 0 ≤ z := by linarith
  unfold geomFactor
  have h1 : 1 - ENNReal.ofReal (1 - p) = ENNReal.ofReal p := by
    rw [one_sub_ofReal hq]
    congr 1
    ring
  have h2 : 1 - ENNReal.ofReal (1 - p) * ENNReal.ofReal z = ENNReal.ofReal (1 - (1 - p) * z) := by
    rw [← ENNReal.ofReal_mul hq, one_sub_ofReal (mul_nonneg hq hz0)]
  rw [h1, h2]
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul ha0]
  apply ENNReal.ofReal_le_ofReal
  calc p * z ≤ p * u := mul_le_mul_of_nonneg_left hzu hp0
    _ ≤ a * (1 - (1 - p) * u) := ha
    _ ≤ a * (1 - (1 - p) * z) := mul_le_mul_of_nonneg_left (by linarith) ha0

/-- `ρ z < 1` from `(1 - p) u < 1`. -/
theorem ofReal_mul_lt_one {p z u : ℝ} (hp1 : p ≤ 1) (hzu : z ≤ u) (hden : (1 - p) * u < 1) :
    ENNReal.ofReal (1 - p) * ENNReal.ofReal z < 1 := by
  have hq : 0 ≤ 1 - p := by linarith
  rw [← ENNReal.ofReal_mul hq, ENNReal.ofReal_lt_one]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hzu hq) hden

/-! ### Bernoulli for the union bound -/

/-- `(1-p)^m ≤ 1 / (1 + m p)`. -/
theorem pow_one_sub_le_inv {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m ≤ 1 / (1 + m * p) := by
  have hpos : 0 < 1 + m * p := by positivity
  rw [le_div_iff₀ hpos]
  have hb : 1 + (m : ℝ) * p ≤ (1 + p) ^ m := one_add_mul_le_pow (by linarith) m
  have hsq : (1 - p) ^ m * (1 + p) ^ m ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  calc (1 - p) ^ m * (1 + m * p) ≤ (1 - p) ^ m * (1 + p) ^ m :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _)
    _ ≤ 1 := hsq

/-- `(1-p)^(m t) ≤ (1 / (1 + m p))^t`. -/
theorem pow_one_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m t : ℕ) :
    (1 - p) ^ (m * t) ≤ (1 / (1 + m * p)) ^ t := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) (pow_one_sub_le_inv hp0 hp1 m) t

end ShrincsGolfCandidate.BigRung.Num

#print axioms ShrincsGolfCandidate.BigRung.Num.zR_le_zU
