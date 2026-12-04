import ShrincsGolfCandidate.W2.Spec.Params
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Joint Failure-Budget Allocation for Wave 2 Completeness (Astra P0 Catch #2)

Splits `FAILURE = 2^-128` cleanly in half (`≤ 2^-129` each):
* **`H_msg` PoW (`2^256` messages, `T_POW = 41,026,688`, `p_pow = 110 / 2^24`):**
  `2^256 · (1 - 110 / 2^24)^41,026,688 ≤ 2^-129`.
* **5 WOTS+C layers (`|WotsInst| = 2^43 + 2^34 + 2^25 + 2^16 + 2^8 ≤ 2^44`,
  `T_WOTS = 7,000,000`, `p_w ≥ 7 / 400,000`):**
  `2^44 · (1 - 7 / 400,000)^7,000,000 ≤ 2^-129`.
* **Joint bound in `ℝ≥0∞`:**
  `2^256 · q_pow^T_POW + WOTS_INST_COUNT · q_wots^T_WOTS ≤ FAILURE`.

All huge exponents stay symbolic in the generic lemmas so no tactic ever expands a multi-million
power.
-/

namespace ShrincsGolfCandidate.W2.Prob
open ShrincsGolf ShrincsGolfCandidate.W2.Spec
open scoped ENNReal

/-- Total distinct WOTS+C leaf instances across all 5 hypertree layers. -/
def WOTS_INST_COUNT : ℕ := 2 ^ 44 + 2 ^ 35 + 2 ^ 26 + 2 ^ 17 + 2 ^ 8

theorem wots_inst_count_le : WOTS_INST_COUNT ≤ 2 ^ 45 := by decide

theorem one_sub_pow_le_exp (p : ℝ) (hp1 : p ≤ 1) (T : ℕ) :
    (1 - p) ^ T ≤ Real.exp (-(p * T)) := by
  have hp0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p); linarith
  calc (1 - p) ^ T ≤ Real.exp (-p) ^ T := pow_le_pow_left₀ hp0 h1 T
    _ = Real.exp (-(p * T)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Generic exponential tail screen: `2^k · (1 - p)^T ≤ 2^(-m)` whenever
`(k + m) · 0.6931471808 ≤ p · T`. Keeps `T` strictly symbolic. -/
theorem cutoff_half_generic (k m : ℕ) (p : ℝ) (T : ℕ)
    (hp1 : p ≤ 1) (hpT : ((k + m : ℕ) : ℝ) * 0.6931471808 ≤ p * T) :
    (2 : ℝ) ^ k * (1 - p) ^ T ≤ (2 : ℝ)⁻¹ ^ m := by
  have hl := Real.log_two_lt_d9
  have hkm0 : (0 : ℝ) ≤ ((k + m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlog : ((k + m : ℕ) : ℝ) * Real.log 2 ≤ p * T := by
    nlinarith [mul_le_mul_of_nonneg_left hl.le hkm0]
  have hexp : Real.exp (-(p * T)) ≤ Real.exp (-(((k + m : ℕ) : ℝ) * Real.log 2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow : Real.exp (-(((k + m : ℕ) : ℝ) * Real.log 2)) = (2 : ℝ)⁻¹ ^ (k + m) := by
    rw [Real.exp_neg, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.exp_log (by positivity),
      Real.rpow_natCast, inv_pow]
  have hT := (one_sub_pow_le_exp p hp1 T).trans (hexp.trans hpow.le)
  calc (2 : ℝ) ^ k * (1 - p) ^ T
      ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ (k + m) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = (2 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ m) := by rw [pow_add]
    _ = ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ)⁻¹ ^ m := by ring
    _ = (2 : ℝ)⁻¹ ^ m := by rw [inv_pow, mul_inv_cancel₀ (by positivity), one_mul]

/-- Half-budget PoW/PORS screen: `2^256 · (1 - 799 / 10^8)^T_POW ≤ 2^-129`. -/
theorem wave2_pow_half_cutoff :
    (2 : ℝ) ^ (256 : ℕ) * (1 - 799 / 10 ^ 8) ^ T_POW ≤ (2 : ℝ)⁻¹ ^ (129 : ℕ) :=
  cutoff_half_generic 256 129 (799 / 10 ^ 8) T_POW (by norm_num) (by unfold T_POW; norm_num)

/-- Half-budget WOTS+C screen: `2^45 · (1 - 7 / 400000)^T_WOTS ≤ 2^-129`. -/
theorem wave2_wots_half_cutoff :
    (2 : ℝ) ^ (45 : ℕ) * (1 - 7 / 400000) ^ T_WOTS ≤ (2 : ℝ)⁻¹ ^ (129 : ℕ) :=
  cutoff_half_generic 45 129 (7 / 400000) T_WOTS (by norm_num) (by unfold T_WOTS; norm_num)

/-- Lift a real cutoff inequality `2^k · (1 - p)^T ≤ 2^-m` to `ℝ≥0∞` for any `q ≤ ofReal (1 - p)`. -/
theorem cutoff_ennreal_of_real {k m T : ℕ} {p : ℝ} {q : ℝ≥0∞}
    (hp1 : p ≤ 1)
    (hq : q ≤ ENNReal.ofReal (1 - p))
    (hreal : (2 : ℝ) ^ k * (1 - p) ^ T ≤ (2 : ℝ)⁻¹ ^ m) :
    (2 : ℝ≥0∞) ^ k * q ^ T ≤ ((2 : ℝ≥0∞) ^ m)⁻¹ := by
  have h1p : 0 ≤ 1 - p := by linarith
  have hcast_lhs : (2 : ℝ≥0∞) ^ k * (ENNReal.ofReal (1 - p)) ^ T =
      ENNReal.ofReal ((2 : ℝ) ^ k * (1 - p) ^ T) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow h1p, ENNReal.ofReal_ofNat]
  have hcast_rhs : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) = ((2 : ℝ≥0∞) ^ m)⁻¹ := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  calc (2 : ℝ≥0∞) ^ k * q ^ T
      ≤ (2 : ℝ≥0∞) ^ k * (ENNReal.ofReal (1 - p)) ^ T := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ k * (1 - p) ^ T) := hcast_lhs
    _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := ENNReal.ofReal_le_ofReal hreal
    _ = ((2 : ℝ≥0∞) ^ m)⁻¹ := hcast_rhs

/-- **Joint Wave 3 completeness cutoff in `ℝ≥0∞`:**
`2^256 · q_pow^T_POW + WOTS_INST_COUNT · q_wots^T_WOTS ≤ FAILURE` (`= 1 / 2^128`). -/
theorem wave2_joint_cutoff_ennreal {q_pow q_wots : ℝ≥0∞}
    (hq_pow : q_pow ≤ ENNReal.ofReal (1 - 799 / 10 ^ 8))
    (hq_wots : q_wots ≤ ENNReal.ofReal (1 - 7 / 400000)) :
    (2 : ℝ≥0∞) ^ (256 : ℕ) * q_pow ^ T_POW + (WOTS_INST_COUNT : ℝ≥0∞) * q_wots ^ T_WOTS ≤
      FAILURE := by
  have h1 : (2 : ℝ≥0∞) ^ (256 : ℕ) * q_pow ^ T_POW ≤ ((2 : ℝ≥0∞) ^ (129 : ℕ))⁻¹ :=
    cutoff_ennreal_of_real (by norm_num) hq_pow wave2_pow_half_cutoff
  have h2 : (WOTS_INST_COUNT : ℝ≥0∞) * q_wots ^ T_WOTS ≤ ((2 : ℝ≥0∞) ^ (129 : ℕ))⁻¹ := by
    have hle : (WOTS_INST_COUNT : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (45 : ℕ) := by
      exact_mod_cast wots_inst_count_le
    calc (WOTS_INST_COUNT : ℝ≥0∞) * q_wots ^ T_WOTS
        ≤ (2 : ℝ≥0∞) ^ (45 : ℕ) * q_wots ^ T_WOTS := by gcongr
      _ ≤ ((2 : ℝ≥0∞) ^ (129 : ℕ))⁻¹ :=
          cutoff_ennreal_of_real (by norm_num) hq_wots wave2_wots_half_cutoff
  have hsum : ((2 : ℝ≥0∞) ^ (129 : ℕ))⁻¹ + ((2 : ℝ≥0∞) ^ (129 : ℕ))⁻¹ = FAILURE := by
    unfold FAILURE
    rw [one_div, ← two_mul, show (129 : ℕ) = 1 + 128 from rfl, pow_add, pow_one,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact (add_le_add h1 h2).trans hsum.le

end ShrincsGolfCandidate.W2.Prob
