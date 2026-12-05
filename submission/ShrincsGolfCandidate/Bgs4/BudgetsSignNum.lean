import ShrincsGolfCandidate.Bgs4.BudgetsSign

/-!
# `S = 2,899 B` SIGN budget: numeric constants (EXT-11)

Rational upper bounds of the exponential-moment factors used by `BudgetsSign`:
`zSign^n ≤ s · 2^ip` from `16 n / BUDGET_SIGN ≤ ip + fa/256` and `2^fa ≤ s^256` (`zSign_pow_le`); exact search
factors `htSf` (`hSf_all`); `(z · fm_l)^range_l ≤ zSign^range_l · 2^-30` (`Fl_le`, from `ht_range_fail`); the affine
attempt bounds `HB 0 4 X ≤ a0 + b0 X` (fresh) and `HB 2 4 X ≤ a2 + b2 X` (danger).
-/

namespace ShrincsGolfCandidate.Bgs4.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open scoped BigOperators ENNReal

theorem zSign_eq_ofReal : zSign = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN)) := by
  unfold zSign COMPRESSION_TAIL_PARAMETER
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

/-- Per-trial factor bound `zSign ≤ 80000237 / 80000000`. -/
noncomputable def zrR : ℝ := 80000237 / 80000000

theorem zSign_le_zr : zSign ≤ ENNReal.ofReal zrR := by
  refine zSign_le_ub.trans (le_of_eq ?_)
  unfold zrR
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

theorem zSign_pow_le (n ip fa : Nat) (s : ℝ) (hs : 0 ≤ s)
    (hexp : 16 * n * 256 ≤ (256 * ip + fa) * BUDGET_SIGN) (hroot : (2 : ℝ) ^ fa ≤ s ^ 256) :
    zSign ^ n ≤ ENNReal.ofReal (s * 2 ^ ip) := by
  have h1 : zSign ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n)) := by
    rw [zSign_eq_ofReal, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h1]
  apply ENNReal.ofReal_le_ofReal
  have hfrac : (2 : ℝ) ^ ((fa : ℝ) / 256) ≤ s := by
    have hx : 0 ≤ (2 : ℝ) ^ ((fa : ℝ) / 256) := by positivity
    rw [← pow_le_pow_iff_left₀ hx hs (by norm_num : (256 : ℕ) ≠ 0),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((fa : ℝ) / 256)) 256, ← Real.rpow_mul (by norm_num),
      show (fa : ℝ) / 256 * ((256 : ℕ) : ℝ) = (fa : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hroot
  calc (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n) ≤ (2 : ℝ) ^ ((ip : ℝ) + (fa : ℝ) / 256) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hc : ((16 * n * 256 : ℕ) : ℝ) ≤ (((256 * ip + fa) * BUDGET_SIGN : ℕ) : ℝ) := by exact_mod_cast hexp
        unfold BUDGET_SIGN at hc ⊢
        push_cast at hc ⊢
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        linarith
    _ = (2 : ℝ) ^ ip * (2 : ℝ) ^ ((fa : ℝ) / 256) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ip * s := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = s * 2 ^ ip := mul_comm _ _

/-- `zSign^F` (forest, `F = 680,366`). -/
noncomputable def zFr : ℝ := ((1879249019 : ℝ) / 1000000000 * 2 ^ 2)

theorem zF_le : zSign ^ BGS_SIGN_BLOCKS ≤ ENNReal.ofReal zFr := by
  unfold zFr
  exact zSign_pow_le BGS_SIGN_BLOCKS 2 233 _ (by norm_num) (by unfold BGS_SIGN_BLOCKS BUDGET_SIGN; norm_num)
    (by norm_num)

/-- `zSign^(htTreeCost l)`. -/
noncomputable def zTr : Nat → ℝ
  | 0 => ((1789856283 : ℝ) / 1000000000 * 2 ^ 2)
  | 1 => ((1789856283 : ℝ) / 1000000000 * 2 ^ 2)
  | 2 => ((1090507733 : ℝ) / 1000000000 * 2 ^ 4)
  | _ => ((400448189 : ℝ) / 250000000 * 2 ^ 1)

/-- `zSign^(htMaxCtr l)`. -/
noncomputable def zRr : Nat → ℝ
  | 0 => ((850053177 : ℝ) / 500000000 * 2 ^ 4)
  | 1 => ((850053177 : ℝ) / 500000000 * 2 ^ 4)
  | 2 => ((32737349 : ℝ) / 20000000 * 2 ^ 4)
  | _ => ((32737349 : ℝ) / 20000000 * 2 ^ 4)

theorem zT_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htTreeCost l ≤ ENNReal.ofReal (zTr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 2 215 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 2 215 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 4 32 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 1 174 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num) (by norm_num)

theorem zR_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 4 196 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 4 196 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 4 182 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 4 182 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)

theorem zTr_nonneg (l : Nat) : 0 ≤ zTr l := by unfold zTr; split <;> norm_num
theorem zRr_nonneg (l : Nat) : 0 ≤ zRr l := by unfold zRr; split <;> norm_num

/-- Exact search factors. -/
noncomputable def Sr (l : Nat) : ℝ := if l < 2 then 1188825 / 1000000 else 1186214 / 1000000

theorem Sr_nonneg (l : Nat) : 0 ≤ Sr l := by unfold Sr; split_ifs <;> norm_num

theorem htSf_eq (l : Nat) : htSf l = ENNReal.ofReal (Sr l) := by
  unfold htSf Sr
  split_ifs <;> rw [ENNReal.ofReal_div_of_pos (by norm_num)] <;> simp

/-- Exact per-query fail mass of layer `l`'s `H_wots` search. -/
noncomputable def fmR (l : Nat) : ℝ := ((2 ^ 136 - N_ACC l : Nat) : ℝ) / 2 ^ 136

theorem failMass_decodeHWots_eq (l : Nat) : failMass (decodeHWots l) = ENNReal.ofReal (fmR l) := by
  rw [failMass_decodeHWots, fmR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

theorem fmR_nonneg (l : Nat) : 0 ≤ fmR l := by unfold fmR; positivity

theorem fmR_le_one (l : Nat) : fmR l ≤ 1 := by
  unfold fmR
  rw [div_le_one (by positivity)]
  have := N_ACC_le l
  exact_mod_cast (Nat.sub_le _ _).trans (le_of_eq rfl)

theorem Fl_le {l : Nat} (hl : l < D_LAYERS) :
    (zSign * failMass (decodeHWots l)) ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l * (1 / 2) ^ 30) := by
  rw [mul_pow, ENNReal.ofReal_mul (zRr_nonneg l), failMass_decodeHWots_eq,
    ← ENNReal.ofReal_pow (fmR_nonneg l)]
  refine mul_le_mul' (zR_le hl) (ENNReal.ofReal_le_ofReal ?_)
  have := ht_range_fail l hl
  unfold PR_BITS at this
  exact this

theorem hSf_all : ∀ l, l < D_LAYERS →
    zSign * ((1 - failMass (decodeHWots l)) + failMass (decodeHWots l) * htSf l) ≤ htSf l := by
  intro l hl
  rw [failMass_decodeHWots_eq, htSf_eq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (fmR_nonneg l), ← ENNReal.ofReal_mul (fmR_nonneg l),
    ← ENNReal.ofReal_add (by linarith [fmR_le_one l]) (mul_nonneg (fmR_nonneg l) (Sr_nonneg l))]
  refine le_trans (mul_le_mul' zSign_le_zr le_rfl) ?_
  rw [← ENNReal.ofReal_mul (by unfold zrR; norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [zrR, fmR, Sr, N_ACC, N_HTX, WOTS_HIT_K, N_HTX_0, N_HTX_2, N_HTX_3] <;> norm_num


/-! ### Affine bounds of one attempt's moment (`2,889 B` generalized carry) -/

/-- Structural binary exponentiation over `k` bits (kernel-reducible, avoids `exponentiation.threshold`). -/
def powBits (b : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 =>
      let h := powBits b (n / 2) k
      if n % 2 = 0 then h * h else b * (h * h)

theorem powBits_eq (b : Nat) : ∀ k n, n < 2 ^ k → powBits b n k = b ^ n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    simp only [pow_zero] at hn
    have hn0 : n = 0 := by omega
    rw [hn0]; rfl
  | succ k ih =>
    intro n hn
    have hd : n / 2 < 2 ^ k := by rw [pow_succ, Nat.mul_comm] at hn; omega
    unfold powBits
    dsimp only
    rw [ih (n / 2) hd]
    split_ifs with he
    · rw [← pow_add]; congr 1; omega
    · rw [← pow_add, ← pow_succ']; congr 1; omega

/-- `D = 512` precision `zSign ^ n` bound (using `powBits` in `Nat` for `2^fa * q^512 ≤ p^512`). -/
theorem zSign_pow_le_512 (n ip fa p q : Nat) (hq : 0 < q) (hfa : fa < 1024)
    (hexp : 16 * n * 512 ≤ (512 * ip + fa) * BUDGET_SIGN)
    (hroot : powBits 2 fa 10 * powBits q 512 10 ≤ powBits p 512 10) :
    zSign ^ n ≤ ENNReal.ofReal (((p : ℝ) / (q : ℝ)) * 2 ^ ip) := by
  rw [powBits_eq 2 10 fa hfa, powBits_eq q 10 512 (by decide), powBits_eq p 10 512 (by decide)] at hroot
  have h1 : zSign ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n)) := by
    rw [zSign_eq_ofReal, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h1]
  apply ENNReal.ofReal_le_ofReal
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hs : 0 ≤ (p : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hqR.le
  have hrootR : (2 : ℝ) ^ fa ≤ ((p : ℝ) / (q : ℝ)) ^ 512 := by
    rw [div_pow, le_div_iff₀ (pow_pos hqR 512)]
    exact_mod_cast hroot
  have hfrac : (2 : ℝ) ^ ((fa : ℝ) / 512) ≤ (p : ℝ) / (q : ℝ) := by
    have hx : 0 ≤ (2 : ℝ) ^ ((fa : ℝ) / 512) := by positivity
    rw [← pow_le_pow_iff_left₀ hx hs (by norm_num : (512 : ℕ) ≠ 0),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((fa : ℝ) / 512)) 512, ← Real.rpow_mul (by norm_num),
      show (fa : ℝ) / 512 * ((512 : ℕ) : ℝ) = (fa : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hrootR
  calc (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n) ≤ (2 : ℝ) ^ ((ip : ℝ) + (fa : ℝ) / 512) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hc : ((16 * n * 512 : ℕ) : ℝ) ≤ (((512 * ip + fa) * BUDGET_SIGN : ℕ) : ℝ) := by exact_mod_cast hexp
        unfold BUDGET_SIGN at hc ⊢
        push_cast at hc ⊢
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        linarith
    _ = (2 : ℝ) ^ ip * (2 : ℝ) ^ ((fa : ℝ) / 512) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ip * ((p : ℝ) / (q : ℝ)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = ((p : ℝ) / (q : ℝ)) * 2 ^ ip := mul_comm _ _

/-- Precomputed `T_3` factor bound `K_T3 = 32 / 10` (`zSign ^ 392638 ≈ 3.1987 ≤ 3.2`). -/
noncomputable def K_T3 : ℝ := 32 / 10

theorem K_T3_pos : 0 < K_T3 := by unfold K_T3; norm_num

theorem zPreT3_le : zSign ^ PRECOMP_T3_BLOCKS ≤ ENNReal.ofReal K_T3 := by
  have h1 := zSign_pow_le_512 PRECOMP_T3_BLOCKS 1 347 1599626 1000000 (by decide) (by decide)
    (by unfold PRECOMP_T3_BLOCKS BUDGET_SIGN; decide) (by decide)
  exact h1.trans (ENNReal.ofReal_le_ofReal (by unfold K_T3; norm_num))

/-- Tighter `D = 512` bounds for carry attempt parameters. -/
noncomputable def zFrC : ℝ := ((1876707 : ℝ) / 1000000) * 2 ^ 2

theorem zFrC_nonneg : 0 ≤ zFrC := by unfold zFrC; norm_num

theorem zFC_le : zSign ^ BGS_SIGN_BLOCKS ≤ ENNReal.ofReal zFrC := by
  unfold zFrC
  exact zSign_pow_le_512 BGS_SIGN_BLOCKS 2 465 1876707 1000000 (by decide) (by decide)
    (by unfold BGS_SIGN_BLOCKS BUDGET_SIGN; decide) (by decide)

noncomputable def zSibR : Nat → ℝ
  | 0 => ((1004070 : ℝ) / 1000000) * 2 ^ 0
  | 1 => ((1004070 : ℝ) / 1000000) * 2 ^ 0
  | 2 => ((1004070 : ℝ) / 1000000) * 2 ^ 0
  | _ => 1

noncomputable def zTrC : Nat → ℝ
  | 0 => ((1780191 : ℝ) / 1000000) * 2 ^ 2
  | 1 => ((1780191 : ℝ) / 1000000) * 2 ^ 2
  | 2 => ((1084619 : ℝ) / 1000000) * 2 ^ 4
  | _ => ((1004070 : ℝ) / 1000000) * 2 ^ 0

noncomputable def zRrC : Nat → ℝ
  | 0 => ((1697807 : ℝ) / 1000000) * 2 ^ 4
  | 1 => ((1697807 : ℝ) / 1000000) * 2 ^ 4
  | 2 => ((1634653 : ℝ) / 1000000) * 2 ^ 4
  | _ => ((1634653 : ℝ) / 1000000) * 2 ^ 4

theorem zSibR_nonneg (l : Nat) : 0 ≤ zSibR l := by unfold zSibR; split <;> norm_num
theorem zTrC_nonneg (l : Nat) : 0 ≤ zTrC l := by unfold zTrC; split <;> norm_num
theorem zRrC_nonneg (l : Nat) : 0 ≤ zRrC l := by unfold zRrC; split <;> norm_num

theorem zSib_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htSibCost l ≤ ENNReal.ofReal (zSibR l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le_512 _ 0 3 1004070 1000000 (by decide) (by decide) (by unfold htSibCost BUDGET_SIGN; decide) (by decide)
  · exact zSign_pow_le_512 _ 0 3 1004070 1000000 (by decide) (by decide) (by unfold htSibCost BUDGET_SIGN; decide) (by decide)
  · exact zSign_pow_le_512 _ 0 3 1004070 1000000 (by decide) (by decide) (by unfold htSibCost BUDGET_SIGN; decide) (by decide)
  · simp [htSibCost, zSibR]

theorem zTC_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htTreeCostCarry l ≤ ENNReal.ofReal (zTrC l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le_512 _ 2 426 1780191 1000000 (by decide) (by decide) (by unfold htTreeCostCarry BUDGET_SIGN; decide) (by decide)
  · exact zSign_pow_le_512 _ 2 426 1780191 1000000 (by decide) (by decide) (by unfold htTreeCostCarry BUDGET_SIGN; decide) (by decide)
  · exact zSign_pow_le_512 _ 4 60 1084619 1000000 (by decide) (by decide) (by unfold htTreeCostCarry BUDGET_SIGN; decide) (by decide)
  · exact zSign_pow_le_512 _ 0 3 1004070 1000000 (by decide) (by decide) (by unfold htTreeCostCarry BUDGET_SIGN; decide) (by decide)

theorem zRC_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRrC l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le_512 _ 4 391 1697807 1000000 (by decide) (by decide) (by unfold htMaxCtr htRadix BUDGET_SIGN; decide) (by decide)
  · exact zSign_pow_le_512 _ 4 391 1697807 1000000 (by decide) (by decide) (by unfold htMaxCtr htRadix BUDGET_SIGN; decide) (by decide)
  · exact zSign_pow_le_512 _ 4 363 1634653 1000000 (by decide) (by decide) (by unfold htMaxCtr htRadix BUDGET_SIGN; decide) (by decide)
  · exact zSign_pow_le_512 _ 4 363 1634653 1000000 (by decide) (by decide) (by unfold htMaxCtr htRadix BUDGET_SIGN; decide) (by decide)

theorem FlC_le {l : Nat} (hl : l < D_LAYERS) :
    (zSign * failMass (decodeHWots l)) ^ htMaxCtr l ≤ ENNReal.ofReal (zRrC l * (1 / 2) ^ 30) := by
  rw [mul_pow, ENNReal.ofReal_mul (zRrC_nonneg l), failMass_decodeHWots_eq,
    ← ENNReal.ofReal_pow (fmR_nonneg l)]
  refine mul_le_mul' (zRC_le hl) (ENNReal.ofReal_le_ofReal ?_)
  have := ht_range_fail l hl
  unfold PR_BITS at this
  exact this

theorem fresh_step {l : Nat} (hl : l < D_LAYERS) {Y : ENNReal} {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hY : Y ≤ ENNReal.ofReal y) :
    zSign ^ htSibCost l * (htSf l * (zSign ^ htTreeCostCarry l * Y) +
        (zSign * failMass (decodeHWots l)) ^ htMaxCtr l * ENNReal.ofReal x) ≤
      ENNReal.ofReal (zSibR l * (Sr l * (zTrC l * y) + zRrC l * (1 / 2) ^ 30 * x)) := by
  have h1 : 0 ≤ zTrC l * y := mul_nonneg (zTrC_nonneg l) hy
  have h2 : 0 ≤ Sr l * (zTrC l * y) := mul_nonneg (Sr_nonneg l) h1
  have h3 : 0 ≤ zRrC l * (1 / 2) ^ 30 := mul_nonneg (zRrC_nonneg l) (by norm_num)
  calc zSign ^ htSibCost l * (htSf l * (zSign ^ htTreeCostCarry l * Y) +
          (zSign * failMass (decodeHWots l)) ^ htMaxCtr l * ENNReal.ofReal x)
      ≤ ENNReal.ofReal (zSibR l) * (ENNReal.ofReal (Sr l) * (ENNReal.ofReal (zTrC l) * ENNReal.ofReal y) +
          ENNReal.ofReal (zRrC l * (1 / 2) ^ 30) * ENNReal.ofReal x) := by
        rw [htSf_eq]
        exact mul_le_mul' (zSib_le hl)
          (add_le_add (mul_le_mul' le_rfl (mul_le_mul' (zTC_le hl) hY)) (mul_le_mul' (FlC_le hl) le_rfl))
    _ = ENNReal.ofReal (zSibR l * (Sr l * (zTrC l * y) + zRrC l * (1 / 2) ^ 30 * x)) := by
        rw [← ENNReal.ofReal_mul (zTrC_nonneg l), ← ENNReal.ofReal_mul (Sr_nonneg l), ← ENNReal.ofReal_mul h3,
          ← ENNReal.ofReal_add h2 (mul_nonneg h3 hx), ← ENNReal.ofReal_mul (zSibR_nonneg l)]

theorem crude_step {l : Nat} (hl : l < D_LAYERS) {Y : ENNReal} {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hY : Y ≤ ENNReal.ofReal y) :
    zSign ^ htSibCost l * (zSign ^ htMaxCtr l * (zSign ^ htTreeCostCarry l * Y + ENNReal.ofReal x)) ≤
      ENNReal.ofReal (zSibR l * (zRrC l * (zTrC l * y + x))) := by
  have h1 : 0 ≤ zTrC l * y := mul_nonneg (zTrC_nonneg l) hy
  calc zSign ^ htSibCost l * (zSign ^ htMaxCtr l * (zSign ^ htTreeCostCarry l * Y + ENNReal.ofReal x))
      ≤ ENNReal.ofReal (zSibR l) *
          (ENNReal.ofReal (zRrC l) * (ENNReal.ofReal (zTrC l) * ENNReal.ofReal y + ENNReal.ofReal x)) :=
        mul_le_mul' (zSib_le hl) (mul_le_mul' (zRC_le hl) (add_le_add (mul_le_mul' (zTC_le hl) hY) le_rfl))
    _ = ENNReal.ofReal (zSibR l * (zRrC l * (zTrC l * y + x))) := by
        rw [← ENNReal.ofReal_mul (zTrC_nonneg l), ← ENNReal.ofReal_add h1 hx,
          ← ENNReal.ofReal_mul (zRrC_nonneg l), ← ENNReal.ofReal_mul (zSibR_nonneg l)]

/-- Real mirror of carry `HB`. -/
noncomputable def hbR (L0 : Nat) : Nat → ℝ → ℝ
  | 0, _ => 1
  | rem + 1, x =>
      zSibR (D_LAYERS - (rem + 1)) *
      (if L0 ≤ D_LAYERS - (rem + 1) then
        Sr (D_LAYERS - (rem + 1)) * (zTrC (D_LAYERS - (rem + 1)) * hbR L0 rem x) +
          zRrC (D_LAYERS - (rem + 1)) * (1 / 2) ^ 30 * x
      else zRrC (D_LAYERS - (rem + 1)) * (zTrC (D_LAYERS - (rem + 1)) * hbR L0 rem x + x))

theorem HB_le_hbR (L0 : Nat) {x : ℝ} (hx : 0 ≤ x) :
    ∀ rem, rem ≤ D_LAYERS → HB L0 rem (ENNReal.ofReal x) ≤ ENNReal.ofReal (hbR L0 rem x) ∧ 0 ≤ hbR L0 rem x := by
  intro rem
  induction rem with
  | zero => intro _; simp [HB, hbR]
  | succ rem ih =>
    intro hrem
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hl : D_LAYERS - (rem + 1) < D_LAYERS := by unfold D_LAYERS at *; omega
    unfold HB hbR
    split_ifs
    · refine ⟨fresh_step hl ih2 hx ih1, ?_⟩
      exact mul_nonneg (zSibR_nonneg _) (add_nonneg (mul_nonneg (Sr_nonneg _) (mul_nonneg (zTrC_nonneg _) ih2))
        (mul_nonneg (mul_nonneg (zRrC_nonneg _) (by norm_num)) hx))
    · refine ⟨crude_step hl ih2 hx ih1, ?_⟩
      exact mul_nonneg (zSibR_nonneg _) (mul_nonneg (zRrC_nonneg _) (add_nonneg (mul_nonneg (zTrC_nonneg _) ih2) hx))

/-- Legacy `2,899 B` affine coefficients (kept intact so `BudgetsSignPot.lean` stays 100% untouched!). -/
noncomputable def a0R : ℝ := ((1112841583419665689653583915333939497432192646093090114113 : ℝ) / 195312500000000000000000000000000000000000000000000000)
noncomputable def b0R : ℝ := ((161811940039391946684457907859443792647201722382419 : ℝ) / 4194304000000000000000000000000000000000000000000000000)
noncomputable def a2R : ℝ := ((355606502563642941153222229269769134261001768322364311097578448753 : ℝ) / 119209289550781250000000000000000000000000000000000000000000)
noncomputable def b2R : ℝ := ((13631266907021809713455376088009919688749886425427519606341888739 : ℝ) / 2560000000000000000000000000000000000000000000000000000000000)

/-- Scaled carry dominance: `zFrC * hbR 0 4 (x / K_T3) ≤ (zFr * (a0R + b0R * x)) / K_T3` for all `x ≥ 0`. -/
theorem hbR0_carry_le {x : ℝ} (hx : 0 ≤ x) :
    zFrC * hbR 0 D_LAYERS (x / K_T3) ≤ (zFr * (a0R + b0R * x)) / K_T3 := by
  have hlin : zFrC * hbR 0 D_LAYERS (x / K_T3) =
      zFrC * hbR 0 D_LAYERS 0 + (zFrC * (hbR 0 D_LAYERS 1 - hbR 0 D_LAYERS 0)) * (x / K_T3) := by
    simp [hbR, D_LAYERS]; ring
  rw [hlin]
  have ha : K_T3 * (zFrC * hbR 0 D_LAYERS 0) ≤ zFr * a0R := by
    simp only [hbR, D_LAYERS, K_T3, zFrC, zSibR, Sr, zTrC, zRrC, zFr, a0R]; norm_num
  have hb : zFrC * (hbR 0 D_LAYERS 1 - hbR 0 D_LAYERS 0) ≤ zFr * b0R := by
    simp only [hbR, D_LAYERS, zFrC, zSibR, Sr, zTrC, zRrC, zFr, b0R]; norm_num
  have hK : (0 : ℝ) < K_T3 := K_T3_pos
  rw [le_div_iff₀ hK]
  have h1 : (zFrC * hbR 0 D_LAYERS 0 + zFrC * (hbR 0 D_LAYERS 1 - hbR 0 D_LAYERS 0) * (x / K_T3)) * K_T3 =
      K_T3 * (zFrC * hbR 0 D_LAYERS 0) + zFrC * (hbR 0 D_LAYERS 1 - hbR 0 D_LAYERS 0) * x := by
    have hKne : K_T3 ≠ 0 := hK.ne'
    field_simp
  rw [h1]
  nlinarith

/-- Scaled carry dominance (danger): `zFrC * hbR 2 4 (x / K_T3) ≤ (zFr * (a2R + b2R * x)) / K_T3` for all `x ≥ 0`. -/
theorem hbR2_carry_le {x : ℝ} (hx : 0 ≤ x) :
    zFrC * hbR 2 D_LAYERS (x / K_T3) ≤ (zFr * (a2R + b2R * x)) / K_T3 := by
  have hlin : zFrC * hbR 2 D_LAYERS (x / K_T3) =
      zFrC * hbR 2 D_LAYERS 0 + (zFrC * (hbR 2 D_LAYERS 1 - hbR 2 D_LAYERS 0)) * (x / K_T3) := by
    simp [hbR, D_LAYERS]; ring
  rw [hlin]
  have ha : K_T3 * (zFrC * hbR 2 D_LAYERS 0) ≤ zFr * a2R := by
    simp only [hbR, D_LAYERS, K_T3, zFrC, zSibR, Sr, zTrC, zRrC, zFr, a2R]; norm_num
  have hb : zFrC * (hbR 2 D_LAYERS 1 - hbR 2 D_LAYERS 0) ≤ zFr * b2R := by
    simp only [hbR, D_LAYERS, zFrC, zSibR, Sr, zTrC, zRrC, zFr, b2R]; norm_num
  have hK : (0 : ℝ) < K_T3 := K_T3_pos
  rw [le_div_iff₀ hK]
  have h1 : (zFrC * hbR 2 D_LAYERS 0 + zFrC * (hbR 2 D_LAYERS 1 - hbR 2 D_LAYERS 0) * (x / K_T3)) * K_T3 =
      K_T3 * (zFrC * hbR 2 D_LAYERS 0) + zFrC * (hbR 2 D_LAYERS 1 - hbR 2 D_LAYERS 0) * x := by
    have hKne : K_T3 ≠ 0 := hK.ne'
    field_simp
  rw [h1]
  nlinarith

theorem HB0_carry_le {x : ℝ} (hx : 0 ≤ x) :
    zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (ENNReal.ofReal (x / K_T3)) ≤
      ENNReal.ofReal ((zFr * (a0R + b0R * x)) / K_T3) := by
  have hxK : 0 ≤ x / K_T3 := div_nonneg hx K_T3_pos.le
  calc zSign ^ BGS_SIGN_BLOCKS * HB 0 D_LAYERS (ENNReal.ofReal (x / K_T3))
      ≤ ENNReal.ofReal zFrC * ENNReal.ofReal (hbR 0 D_LAYERS (x / K_T3)) :=
        mul_le_mul' zFC_le (HB_le_hbR 0 hxK D_LAYERS le_rfl).1
    _ = ENNReal.ofReal (zFrC * hbR 0 D_LAYERS (x / K_T3)) := (ENNReal.ofReal_mul zFrC_nonneg).symm
    _ ≤ ENNReal.ofReal ((zFr * (a0R + b0R * x)) / K_T3) := ENNReal.ofReal_le_ofReal (hbR0_carry_le hx)

theorem HB2_carry_le {x : ℝ} (hx : 0 ≤ x) :
    zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (ENNReal.ofReal (x / K_T3)) ≤
      ENNReal.ofReal ((zFr * (a2R + b2R * x)) / K_T3) := by
  have hxK : 0 ≤ x / K_T3 := div_nonneg hx K_T3_pos.le
  calc zSign ^ BGS_SIGN_BLOCKS * HB 2 D_LAYERS (ENNReal.ofReal (x / K_T3))
      ≤ ENNReal.ofReal zFrC * ENNReal.ofReal (hbR 2 D_LAYERS (x / K_T3)) :=
        mul_le_mul' zFC_le (HB_le_hbR 2 hxK D_LAYERS le_rfl).1
    _ = ENNReal.ofReal (zFrC * hbR 2 D_LAYERS (x / K_T3)) := (ENNReal.ofReal_mul zFrC_nonneg).symm
    _ ≤ ENNReal.ofReal ((zFr * (a2R + b2R * x)) / K_T3) := ENNReal.ofReal_le_ofReal (hbR2_carry_le hx)

end ShrincsGolfCandidate.Bgs4.Budgets
