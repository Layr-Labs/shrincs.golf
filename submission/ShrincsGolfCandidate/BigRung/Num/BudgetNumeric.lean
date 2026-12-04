/-
Stream NUM (in PROB). The signing-budget instance for the FROZEN rates and cutoffs:

    z^c0 · G_D · G_0 · G_1 · G_2 · G_3 ≤ 2^16,    z = 2^(16/B), c0 = 3,423,740, B = 3,744,996

(`Skeleton.BudgetNumeric`), and `ρ z < 1` for the five searches (the side condition of the factoring
lemma). Per-factor bounds at `zU ≥ z` (`Num.Base`): `G_D ≤ 1.25` (exact 1.24363), `G_0 = G_1 = G_2 ≤ 1.13`
(1.12507), `G_3 ≤ 1.225` (1.21882); product `≤ 2.37 ≤ 2^(5/4) ≤ 2^(16 (B - c0) / B) = 2^1.3725`.
(The reported value `2^15.7375` is `z^c0 · ∏ G` with the exact factors, `2^14.6274 · 2^1.1101`.)
-/
import ShrincsGolfCandidate.BigRung.Num.Base

namespace ShrincsGolfCandidate.BigRung.Num

open ShrincsGolf ENNReal ShrincsGolfCandidate.BigRung.Skeleton

/-- Rational bounds of the four layer factors. -/
noncomputable def aL : Fin LAYERS → ℝ := ![113 / 100, 113 / 100, 113 / 100, 1225 / 1000]

theorem aL_vals : aL 0 = 113 / 100 ∧ aL 1 = 113 / 100 ∧ aL 2 = 113 / 100 ∧ aL 3 = 1225 / 1000 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem aL_nonneg (i : Fin LAYERS) : 0 ≤ aL i := by
  fin_cases i <;> norm_num [aL]

theorem digest_cleared : (1 - pD) * zU < 1 ∧ pD * zU ≤ 125 / 100 * (1 - (1 - pD) * zU) := by
  norm_num [pD, ADMISSIBLE_NUM, ADMISSIBLE_DEN, GATE_THRESHOLD, CODEWORDS, FOREST_TREES, GATE_BITS,
    RANK_BITS, zU]

theorem layer_cleared (i : Fin LAYERS) :
    (1 - pL i) * zU < 1 ∧ pL i * zU ≤ aL i * (1 - (1 - pL i) * zU) := by
  fin_cases i <;> norm_num [pL, aL, layerCodewords, zU, LOWER_CODEWORDS, TOP_CODEWORDS]

theorem digest_factor_le : geomFactor digestRejectBound budgetBase ≤ ENNReal.ofReal (125 / 100) := by
  rw [digestRejectBound_eq, budgetBase_eq]
  exact geomFactor_le_ofReal pD_nonneg pD_le_one one_le_zR zR_le_zU (by norm_num) digest_cleared.2

theorem layer_factor_le (i : Fin LAYERS) :
    geomFactor (layerRejectBound i) budgetBase ≤ ENNReal.ofReal (aL i) := by
  rw [layerRejectBound_eq, budgetBase_eq]
  exact geomFactor_le_ofReal (pL_nonneg i) (pL_le_one i) one_le_zR zR_le_zU (aL_nonneg i)
    (layer_cleared i).2

/-- `ρ z < 1` for the digest search. -/
theorem digestRejectBound_mul_lt : digestRejectBound * budgetBase < 1 := by
  rw [digestRejectBound_eq, budgetBase_eq]
  exact ofReal_mul_lt_one pD_le_one zR_le_zU digest_cleared.1

/-- `ρ z < 1` for the layer searches. -/
theorem layerRejectBound_mul_lt (i : Fin LAYERS) : layerRejectBound i * budgetBase < 1 := by
  rw [layerRejectBound_eq, budgetBase_eq]
  exact ofReal_mul_lt_one (pL_le_one i) zR_le_zU (layer_cleared i).1

theorem rejectBound_mul_lt (s : SearchId) : rejectBound s * budgetBase < 1 := by
  cases s with
  | inl _ => exact digestRejectBound_mul_lt
  | inr key => exact layerRejectBound_mul_lt key.1

/-- The five factors: at most `2.37`. -/
theorem searchFactors_le : searchFactors ≤ ENNReal.ofReal (237 / 100) := by
  unfold searchFactors
  rw [Fin.prod_univ_four]
  calc geomFactor digestRejectBound budgetBase *
        (geomFactor (layerRejectBound 0) budgetBase * geomFactor (layerRejectBound 1) budgetBase *
          geomFactor (layerRejectBound 2) budgetBase * geomFactor (layerRejectBound 3) budgetBase)
      ≤ ENNReal.ofReal (125 / 100) *
        (ENNReal.ofReal (aL 0) * ENNReal.ofReal (aL 1) * ENNReal.ofReal (aL 2) * ENNReal.ofReal (aL 3)) :=
        mul_le_mul' digest_factor_le (mul_le_mul' (mul_le_mul' (mul_le_mul' (layer_factor_le 0)
          (layer_factor_le 1)) (layer_factor_le 2)) (layer_factor_le 3))
    _ = ENNReal.ofReal (125 / 100 * (aL 0 * aL 1 * aL 2 * aL 3)) := by
        rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (aL_nonneg 0) (aL_nonneg 1)) (aL_nonneg 2)),
          ENNReal.ofReal_mul (mul_nonneg (aL_nonneg 0) (aL_nonneg 1)), ENNReal.ofReal_mul (aL_nonneg 0)]
    _ ≤ ENNReal.ofReal (237 / 100) := by
        apply ENNReal.ofReal_le_ofReal
        rw [aL_vals.1, aL_vals.2.1, aL_vals.2.2.1, aL_vals.2.2.2]
        norm_num

theorem le_two_rpow_five_fourths : (237 / 100 : ℝ) ≤ 2 ^ ((5 : ℝ) / 4) := by
  have e : (2 : ℝ) ^ ((5 : ℝ) / 4) = (32 : ℝ) ^ ((4 : ℝ)⁻¹) := by
    rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e, Real.le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- **The budget inequality for the frozen parameters** (`Skeleton.BudgetNumeric`). -/
theorem budget_numeric : BudgetNumeric := by
  unfold BudgetNumeric
  have hz : budgetBase ^ SIGN_FIXED_BLOCKS =
      ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) * 3423740 / 3744996)) := by
    rw [budgetBase_eq, ← ENNReal.ofReal_pow (by linarith [one_le_zR])]
    congr 1
    unfold zR
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    simp only [COMPRESSION_TAIL_PARAMETER, BUDGET_SIGN, SIGN_FIXED_BLOCKS]
    norm_num
  rw [hz]
  calc ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) * 3423740 / 3744996)) * searchFactors
      ≤ ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) * 3423740 / 3744996)) * ENNReal.ofReal (2 ^ ((5 : ℝ) / 4)) :=
        mul_le_mul' le_rfl (searchFactors_le.trans (ENNReal.ofReal_le_ofReal le_two_rpow_five_fourths))
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) * 3423740 / 3744996 + 5 / 4)) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add (by norm_num)]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (16 : ℝ)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    _ = (2 : ℝ≥0∞) ^ COMPRESSION_TAIL_PARAMETER := by
        rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        rfl

end ShrincsGolfCandidate.BigRung.Num

#print axioms ShrincsGolfCandidate.BigRung.Num.budget_numeric
#print axioms ShrincsGolfCandidate.BigRung.Num.rejectBound_mul_lt
