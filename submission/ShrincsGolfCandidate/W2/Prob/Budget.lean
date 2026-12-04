import ShrincsGolfCandidate.W2.Prob.Rates
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Compression Budgets: Stage Certificates, MGF Composition, and Wave 2 Numerics

* `stage_bound_of_cert`: subtraction-free geometric MGF certificate `G = 1 + D`.
* `expectedValue_seq_mul_le`: multiplicative MGF composition across sequential stages.
* `z_le`: `2^(16 / BUDGET_SIGN) ≤ 1 + 2962 / 10^9`.
* Concrete Wave 2 certificates (`wave2_pow_stage_cert`, `wave2_wots_stage_cert`) wired directly
  to `Spec.powGood` and `Spec.wotsDigestGood`, plus `wave2_sign_budget_numeric` and
  `wave2_keygen_budget_numeric`.
-/

namespace ShrincsGolfCandidate.W2.Prob
open OracleComp OracleSpec ShrincsGolf OracleComp.EvalDist ShrincsGolfCandidate.W2.Spec
open scoped ENNReal NNReal

/-- Subtraction-free certificate for one retry stage, with `G = 1 + D`. -/
theorem stage_bound_of_cert (p q z : ℝ≥0∞) (qb zb D : ℝ≥0) (hpq : p + q = 1) (hq : q ≤ qb)
    (hz : z ≤ zb) (hcert : zb * (1 + qb * D) ≤ 1 + D) :
    p * z + q * (z * (1 + (D : ℝ≥0∞))) ≤ 1 + (D : ℝ≥0∞) := by
  calc p * z + q * (z * (1 + (D : ℝ≥0∞))) = z * ((p + q) + q * D) := by ring
    _ = z * (1 + q * D) := by rw [hpq]
    _ ≤ (zb : ℝ≥0∞) * (1 + (qb : ℝ≥0∞) * D) := by gcongr
    _ = ((zb * (1 + qb * D) : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
    _ ≤ ((1 + D : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hcert
    _ = 1 + (D : ℝ≥0∞) := by push_cast; ring

/-- Moments of sequential stages multiply. -/
theorem expectedValue_seq_mul_le {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (G₁ G₂ : ℝ≥0∞) (h₁ : expectedValue mx f ≤ G₁)
    (h₂ : ∀ x ∈ support mx, expectedValue (my x) g ≤ G₂) :
    expectedValue (mx >>= fun x => (fun y => (x, y)) <$> my x) (fun r => f r.1 * g r.2)
      ≤ G₁ * G₂ := by
  rw [expectedValue_bind]
  calc expectedValue mx (fun x => expectedValue ((fun y => (x, y)) <$> my x)
          (fun r => f r.1 * g r.2))
      = expectedValue mx (fun x => f x * expectedValue (my x) g) := by
        refine congrArg _ (funext fun x => ?_)
        rw [expectedValue_map, expectedValue_def, expectedValue_def, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => by ring
    _ ≤ expectedValue mx (fun x => f x * G₂) := by
        refine expectedValue_mono_of_support fun x hx => ?_
        gcongr; exact h₂ x hx
    _ = expectedValue mx f * G₂ := expectedValue_mul_const _ _ _
    _ ≤ G₁ * G₂ := by gcongr

/-! ### Wave 2 base `z = 2^(16 / BUDGET_SIGN)` and stage certificates -/

/-- Exact MGF base for signing: `z = 2^(16 / 3,744,996)`. -/
noncomputable def zSign : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN)

theorem zSign_pow_eq (n : ℕ) :
    zSign ^ n = (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (n : ℝ) / BUDGET_SIGN) := by
  unfold zSign
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  ring

theorem zSign_ge_one : (1 : ℝ≥0∞) ≤ zSign := by
  unfold zSign
  have h0 : (0 : ℝ) ≤ (COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN := by
    unfold COMPRESSION_TAIL_PARAMETER BUDGET_SIGN; positivity
  calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (0 : ℝ) := by simp
    _ ≤ (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) / BUDGET_SIGN) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) h0

theorem z_le_real : (2 : ℝ) ^ ((16 : ℝ) / 3744996) ≤ 1 + 2962 / 10 ^ 9 := by
  have hl := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set y := (16 : ℝ) / 3744996 * Real.log 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 16 / 3744996 * 0.6931471808 := by rw [hy]; gcongr
  have hyle : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; linarith
  have hexp := Real.abs_exp_sub_one_sub_id_le hyle
  have hpow : (2 : ℝ) ^ ((16 : ℝ) / 3744996) = Real.exp y := by
    rw [Real.rpow_def_of_pos (by norm_num), hy, mul_comm]
  rw [hpow]
  have : Real.exp y ≤ 1 + y + y ^ 2 := by
    have := (abs_le.mp hexp).2; linarith
  nlinarith [this, hy1, hy0]

theorem zSign_le : zSign ≤ ((1 + 2962 / 10 ^ 9 : ℝ≥0) : ℝ≥0∞) := by
  unfold zSign COMPRESSION_TAIL_PARAMETER BUDGET_SIGN
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [show ((1 + 2962 / 10 ^ 9 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 + 2962 / 10 ^ 9) by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; congr 1]
  exact ENNReal.ofReal_le_ofReal z_le_real

noncomputable def G_POW : ℝ≥0∞ := 1 + ((13 / 20 : ℝ≥0) : ℝ≥0∞)
noncomputable def G_WOTS : ℝ≥0∞ := 1 + ((11 / 50 : ℝ≥0) : ℝ≥0∞)

theorem G_POW_ge_one : 1 ≤ G_POW := le_self_add
theorem G_WOTS_ge_one : 1 ≤ G_WOTS := le_self_add

theorem wave2_pow_stage_cert :
    goodProb powGood * zSign + badProb powGood * (zSign * G_POW) ≤ G_POW := by
  refine stage_bound_of_cert (goodProb powGood) (badProb powGood) zSign
    (1 - (128 : ℝ≥0) / 2 ^ 24) (1 + 2962 / 10 ^ 9) (13 / 20)
    (goodProb_add_badProb powGood) badProb_powGood_le_nnreal zSign_le ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [NNReal.coe_sub (show (128 : ℝ≥0) / 2 ^ 24 ≤ 1 by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  push_cast
  norm_num

theorem wave2_wots_stage_cert :
    goodProb wotsDigestGood * zSign + badProb wotsDigestGood * (zSign * G_WOTS) ≤ G_WOTS := by
  refine stage_bound_of_cert (goodProb wotsDigestGood) (badProb wotsDigestGood) zSign
    (1 - (7 : ℝ≥0) / 400000) (1 + 2962 / 10 ^ 9) (11 / 50)
    (goodProb_add_badProb wotsDigestGood) badProb_wotsDigestGood_le_nnreal zSign_le ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [NNReal.coe_sub (show (7 : ℝ≥0) / 400000 ≤ 1 by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  push_cast
  norm_num

/-- `2^(69/5) · G ≤ 2^16` from the integer-power certificate `G^5 ≤ 2^11`. -/
theorem two_rpow_69_div_5_mul_le (G : ℝ≥0) (hG : (G : ℝ) ^ 5 ≤ 2 ^ 11) :
    (2 : ℝ≥0∞) ^ ((69 : ℝ) / 5) * (G : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (16 : ℕ) := by
  have h1 : (2 : ℝ≥0∞) ^ ((69 : ℝ) / 5) = ENNReal.ofReal ((2 : ℝ) ^ ((69 : ℝ) / 5)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : (G : ℝ≥0∞) = ENNReal.ofReal (G : ℝ) := by simp
  have h3 : (2 : ℝ≥0∞) ^ (16 : ℕ) = ENNReal.ofReal ((2 : ℝ) ^ (16 : ℕ)) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  rw [h1, h2, h3, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have ha : 0 ≤ (2 : ℝ) ^ ((69 : ℝ) / 5) * (G : ℝ) := by positivity
  have hb : (0 : ℝ) ≤ 2 ^ (16 : ℕ) := by positivity
  rw [← pow_le_pow_iff_left₀ ha hb (by norm_num : (5 : ℕ) ≠ 0), mul_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ ((69 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
  have h69 : (69 : ℝ) / 5 * ((5 : ℕ) : ℝ) = ((69 : ℕ) : ℝ) := by norm_num
  rw [h69, Real.rpow_natCast]
  have hGnn : (0 : ℝ) ≤ (G : ℝ) ^ 5 := by positivity
  calc (2 : ℝ) ^ (69 : ℕ) * (G : ℝ) ^ 5 ≤ 2 ^ (69 : ℕ) * 2 ^ 11 :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = ((2 : ℝ) ^ (16 : ℕ)) ^ 5 := by norm_num

/-- **Wave 2 signing budget numeric ceiling:**
`zSign^SIGN_DET_COMPRESSIONS · G_POW · G_WOTS^5 ≤ 2^16` (deterministic part bounded by the
fractional exponent `2^(69/5)`, since `16 · 3,228,920 / 3,744,996 ≈ 13.795 ≤ 13.8`). -/
theorem wave2_sign_budget_numeric :
    zSign ^ SIGN_DET_COMPRESSIONS * G_POW * G_WOTS ^ 5 ≤
      (2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [zSign_pow_eq]
  have hdet : SIGN_DET_COMPRESSIONS = 3228920 := compression_constants_exact.2.2.2.2.2.2.1
  rw [hdet]
  unfold G_POW G_WOTS COMPRESSION_TAIL_PARAMETER BUDGET_SIGN
  have h69 : (2 : ℝ≥0∞) ^ ((16 : ℝ) * (3228920 : ℕ) / 3744996) ≤ 2 ^ ((69 : ℝ) / 5) :=
    ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hG : (((1 + 13 / 20) * (1 + 11 / 50) ^ 5 : ℝ≥0) : ℝ) ^ 5 ≤ 2 ^ 11 := by
    push_cast; norm_num
  have hfin := two_rpow_69_div_5_mul_le ((1 + 13 / 20) * (1 + 11 / 50) ^ 5) hG
  have hG1 : (1 : ℝ≥0∞) + ((13 / 20 : ℝ≥0) : ℝ≥0∞) = ((1 + 13 / 20 : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  have hG2 : (1 : ℝ≥0∞) + ((11 / 50 : ℝ≥0) : ℝ≥0∞) = ((1 + 11 / 50 : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [hG1, hG2]
  calc (2 : ℝ≥0∞) ^ ((16 : ℝ) * (3228920 : ℕ) / 3744996) *
          ((1 + 13 / 20 : ℝ≥0) : ℝ≥0∞) * ((1 + 11 / 50 : ℝ≥0) : ℝ≥0∞) ^ 5
      ≤ 2 ^ ((69 : ℝ) / 5) * ((1 + 13 / 20 : ℝ≥0) : ℝ≥0∞) * ((1 + 11 / 50 : ℝ≥0) : ℝ≥0∞) ^ 5 := by
        gcongr
    _ = 2 ^ ((69 : ℝ) / 5) * (((1 + 13 / 20) * (1 + 11 / 50) ^ 5 : ℝ≥0) : ℝ≥0∞) := by
        push_cast; ring
    _ ≤ 2 ^ (16 : ℕ) := hfin

/-- **Wave 2 keygen budget numeric ceiling:** deterministic `326,911 ≤ 395,263`. -/
theorem wave2_keygen_budget_numeric :
    (2 : ℝ≥0∞) ^ ((COMPRESSION_TAIL_PARAMETER : ℝ) * (KEYGEN_COMPRESSIONS : ℝ) / BUDGET_KEYGEN) ≤
      (2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER := by
  rw [← ENNReal.rpow_natCast]
  refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  unfold COMPRESSION_TAIL_PARAMETER BUDGET_KEYGEN
  have hk : KEYGEN_COMPRESSIONS = 326911 := compression_constants_exact.2.2.2.2.1
  rw [hk]
  norm_num

end ShrincsGolfCandidate.W2.Prob
