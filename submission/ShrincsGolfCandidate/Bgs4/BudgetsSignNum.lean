import ShrincsGolfCandidate.Bgs4.BudgetsSign

/-!
# `S = 2,873 B` SIGN budget: numeric constants (`W10-2873`)

Rational upper bounds of the exponential-moment factors used by `BudgetsSign`:
`zSign^n ≤ s · 2^ip` from `16 n / BUDGET_SIGN ≤ ip + fa/1024` and `2^fa ≤ s^1024` (`zSign_pow_le`);
exact search factors `htSf` (`hSf_all`); `(z · fm_l)^range_l ≤ zSign^range_l · 2^(-30)` (`Fl_le`);
the affine attempt bounds `HB 0 4 X ≤ a0 + b0 X` (fresh) and `HB 2 4 X ≤ a2 + b2 X` (danger).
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
    (hexp : 16 * n * 1024 ≤ (1024 * ip + fa) * BUDGET_SIGN) (hroot : (2 : ℝ) ^ fa ≤ s ^ 1024) :
    zSign ^ n ≤ ENNReal.ofReal (s * 2 ^ ip) := by
  have h1 : zSign ^ n = ENNReal.ofReal ((2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n)) := by
    rw [zSign_eq_ofReal, ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h1]
  apply ENNReal.ofReal_le_ofReal
  have hfrac : (2 : ℝ) ^ ((fa : ℝ) / 1024) ≤ s := by
    have hx : 0 ≤ (2 : ℝ) ^ ((fa : ℝ) / 1024) := by positivity
    rw [← pow_le_pow_iff_left₀ hx hs (by norm_num : (1024 : ℕ) ≠ 0),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((fa : ℝ) / 1024)) 1024, ← Real.rpow_mul (by norm_num),
      show (fa : ℝ) / 1024 * ((1024 : ℕ) : ℝ) = (fa : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact hroot
  calc (2 : ℝ) ^ ((16 : ℝ) / BUDGET_SIGN * n) ≤ (2 : ℝ) ^ ((ip : ℝ) + (fa : ℝ) / 1024) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hc : ((16 * n * 1024 : ℕ) : ℝ) ≤ (((1024 * ip + fa) * BUDGET_SIGN : ℕ) : ℝ) := by exact_mod_cast hexp
        unfold BUDGET_SIGN at hc ⊢
        push_cast at hc ⊢
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        linarith
    _ = (2 : ℝ) ^ ip * (2 : ℝ) ^ ((fa : ℝ) / 1024) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ip * s := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = s * 2 ^ ip := mul_comm _ _

private theorem root1024_of_nat {fa num den : Nat} (hden : 0 < den)
    (h : 2 ^ fa * den ^ 1024 ≤ num ^ 1024) :
    (2 : ℝ) ^ fa ≤ ((num : ℝ) / (den : ℝ)) ^ 1024 := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast h

/-- `zSign^(1 + KEYGEN_PAD_BLOCKS)` (upfront `wirePrfMsg` + `buildL3CacheM`, `394,508` blocks). -/
noncomputable def zL3r : ℝ := (((201039 : ℝ) / 125000) * 2 ^ 1)

theorem zL3r_nonneg : 0 ≤ zL3r := by unfold zL3r; norm_num

set_option exponentiation.threshold 2048 in
theorem zL3_le : zSign ^ (1 + KEYGEN_PAD_BLOCKS) ≤ ENNReal.ofReal zL3r := by
  unfold zL3r
  exact zSign_pow_le (1 + KEYGEN_PAD_BLOCKS) 1 702 _ (by norm_num)
    (by unfold KEYGEN_PAD_BLOCKS BUDGET_SIGN; norm_num)
    (root1024_of_nat (by decide) (by decide +kernel))

/-- `zSign^F` (forest, `F = 708,254`). -/
noncomputable def zFr : ℝ := (((203689 : ℝ) / 200000) * 2 ^ 3)

set_option exponentiation.threshold 2048 in
theorem zF_le : zSign ^ BGS_SIGN_BLOCKS ≤ ENNReal.ofReal zFr := by
  unfold zFr
  exact zSign_pow_le BGS_SIGN_BLOCKS 3 27 _ (by norm_num)
    (by unfold BGS_SIGN_BLOCKS BUDGET_SIGN; norm_num)
    (root1024_of_nat (by decide) (by decide +kernel))

/-- `zSign^(htTreeCost l)` (`[664062, 664062, 964606, 941]`). -/
noncomputable def zTr : Nat → ℝ
  | 0 => (((357487 : ℝ) / 200000) * 2 ^ 2)
  | 1 => (((357487 : ℝ) / 200000) * 2 ^ 2)
  | 2 => (((136037 : ℝ) / 125000) * 2 ^ 4)
  | _ => ((1003391 : ℝ) / 1000000)

/-- `zSign^(htMaxCtr l)` (`[1151867, 1151867, 1101873, 1101873]`). -/
noncomputable def zRr : Nat → ℝ
  | 0 => (((118411 : ℝ) / 62500) * 2 ^ 4)
  | 1 => (((118411 : ℝ) / 62500) * 2 ^ 4)
  | 2 => (((1633547 : ℝ) / 1000000) * 2 ^ 4)
  | _ => (((1633547 : ℝ) / 1000000) * 2 ^ 4)

set_option exponentiation.threshold 2048 in
theorem zT_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htTreeCost l ≤ ENNReal.ofReal (zTr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 2 858 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))
  · exact zSign_pow_le _ 2 858 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))
  · exact zSign_pow_le _ 4 125 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))
  · have h1 := zSign_pow_le (htTreeCost 3) 0 5 ((1003391 : ℝ) / 1000000) (by norm_num)
      (by unfold htTreeCost BUDGET_SIGN; norm_num) (root1024_of_nat (by decide) (by decide +kernel))
    simpa [zTr] using h1

/-- `zSign^(htSibCost l)` (`htSibCost = [1296, 1296, 941, 0]`). -/
noncomputable def zSibR : Nat → ℝ
  | 0 => ((100407 : ℝ) / 100000)
  | 1 => ((100407 : ℝ) / 100000)
  | 2 => ((1003391 : ℝ) / 1000000)
  | _ => 1

theorem zSibR_nonneg (l : Nat) : 0 ≤ zSibR l := by unfold zSibR; split <;> norm_num

set_option exponentiation.threshold 2048 in
theorem zSib_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htSibCost l ≤ ENNReal.ofReal (zSibR l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have h1 := zSign_pow_le (htSibCost 0) 0 6 ((100407 : ℝ) / 100000) (by norm_num)
      (by unfold htSibCost htMerged htLeafBlocks BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))
    simpa [zSibR] using h1
  · have h1 := zSign_pow_le (htSibCost 1) 0 6 ((100407 : ℝ) / 100000) (by norm_num)
      (by unfold htSibCost htMerged htLeafBlocks BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))
    simpa [zSibR] using h1
  · have h1 := zSign_pow_le (htSibCost 2) 0 5 ((1003391 : ℝ) / 1000000) (by norm_num)
      (by unfold htSibCost htMerged htLeafBlocks BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))
    simpa [zSibR] using h1
  · simp [htSibCost, htMerged, zSibR]

set_option exponentiation.threshold 2048 in
theorem zR_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 4 944 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))
  · exact zSign_pow_le _ 4 944 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))
  · exact zSign_pow_le _ 4 725 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))
  · exact zSign_pow_le _ 4 725 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num)
      (root1024_of_nat (by decide) (by decide +kernel))

theorem zTr_nonneg (l : Nat) : 0 ≤ zTr l := by unfold zTr; split <;> norm_num
theorem zRr_nonneg (l : Nat) : 0 ≤ zRr l := by unfold zRr; split <;> norm_num

/-- Exact search factors. -/
noncomputable def Sr (l : Nat) : ℝ := if l < 2 then 1196319546 / 1000000000 else 1186212154 / 1000000000

theorem Sr_nonneg (l : Nat) : 0 ≤ Sr l := by unfold Sr; split_ifs <;> norm_num

theorem htSf_eq (l : Nat) : htSf l = ENNReal.ofReal (Sr l) := by
  unfold htSf Sr
  split_ifs <;> rw [ENNReal.ofReal_div_of_pos (by norm_num)] <;> simp

/-- Exact per-query fail mass of layer `l`'s `H_wots` search. -/
noncomputable def fmR (l : Nat) : ℝ := ((2 ^ 136 - N_ACC l : Nat) : ℝ) / 2 ^ 136

theorem failMass_decodeHWotsTarget_eq (l : Nat) : failMass (decodeHWotsTarget l 0) = ENNReal.ofReal (fmR l) := by
  rw [failMass_decodeHWotsTarget_zero, fmR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

theorem fmR_nonneg (l : Nat) : 0 ≤ fmR l := by unfold fmR; positivity

theorem fmR_le_one (l : Nat) : fmR l ≤ 1 := by
  unfold fmR
  rw [div_le_one (by positivity)]
  have := N_ACC_le l
  exact_mod_cast (Nat.sub_le _ _).trans (le_of_eq rfl)

theorem Fl_le {l : Nat} (hl : l < D_LAYERS) :
    (zSign * failMass (decodeHWotsTarget l 0)) ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l * (1 / 2) ^ PR_BITS) := by
  rw [mul_pow, ENNReal.ofReal_mul (zRr_nonneg l), failMass_decodeHWotsTarget_eq,
    ← ENNReal.ofReal_pow (fmR_nonneg l)]
  exact mul_le_mul' (zR_le hl) (ENNReal.ofReal_le_ofReal (ht_range_fail l hl))

theorem hSf_all : ∀ l, l < D_LAYERS →
    zSign * ((1 - failMass (decodeHWotsTarget l 0)) + failMass (decodeHWotsTarget l 0) * htSf l) ≤ htSf l := by
  intro l hl
  rw [failMass_decodeHWotsTarget_eq, htSf_eq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (fmR_nonneg l), ← ENNReal.ofReal_mul (fmR_nonneg l),
    ← ENNReal.ofReal_add (by linarith [fmR_le_one l]) (mul_nonneg (fmR_nonneg l) (Sr_nonneg l))]
  refine le_trans (mul_le_mul' zSign_le_zr le_rfl) ?_
  rw [← ENNReal.ofReal_mul (by unfold zrR; norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp only [zrR, fmR, Sr, N_ACC, N_HTX, WOTS_HIT_K, N_HTX_0, N_HTX_2, N_HTX_3] <;> norm_num

/-! ### Affine bounds of one attempt's moment -/

theorem fresh_step {l : Nat} (hl : l < D_LAYERS) {Y : ENNReal} {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hY : Y ≤ ENNReal.ofReal y) :
    zSign ^ htSibCost l * (htSf l * (zSign ^ htTreeCost l * Y) +
        (zSign * failMass (decodeHWotsTarget l 0)) ^ htMaxCtr l * ENNReal.ofReal x) ≤
      ENNReal.ofReal (zSibR l * (Sr l * (zTr l * y) + zRr l * (1 / 2) ^ PR_BITS * x)) := by
  have h1 : 0 ≤ zTr l * y := mul_nonneg (zTr_nonneg l) hy
  have h2 : 0 ≤ Sr l * (zTr l * y) := mul_nonneg (Sr_nonneg l) h1
  have h3 : 0 ≤ zRr l * (1 / 2) ^ PR_BITS := mul_nonneg (zRr_nonneg l) (by positivity)
  have h4 : 0 ≤ zRr l * (1 / 2) ^ PR_BITS * x := mul_nonneg h3 hx
  calc zSign ^ htSibCost l * (htSf l * (zSign ^ htTreeCost l * Y) +
          (zSign * failMass (decodeHWotsTarget l 0)) ^ htMaxCtr l * ENNReal.ofReal x)
      ≤ ENNReal.ofReal (zSibR l) * (ENNReal.ofReal (Sr l) * (ENNReal.ofReal (zTr l) * ENNReal.ofReal y) +
          ENNReal.ofReal (zRr l * (1 / 2) ^ PR_BITS) * ENNReal.ofReal x) := by
        rw [htSf_eq]
        exact mul_le_mul' (zSib_le hl)
          (add_le_add (mul_le_mul' le_rfl (mul_le_mul' (zT_le hl) hY)) (mul_le_mul' (Fl_le hl) le_rfl))
    _ = ENNReal.ofReal (zSibR l * (Sr l * (zTr l * y) + zRr l * (1 / 2) ^ PR_BITS * x)) := by
        rw [← ENNReal.ofReal_mul (zTr_nonneg l), ← ENNReal.ofReal_mul (Sr_nonneg l),
          ← ENNReal.ofReal_mul h3, ← ENNReal.ofReal_add h2 h4, ← ENNReal.ofReal_mul (zSibR_nonneg l)]

theorem crude_step {l : Nat} (hl : l < D_LAYERS) {Y : ENNReal} {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hY : Y ≤ ENNReal.ofReal y) :
    zSign ^ htSibCost l * (zSign ^ htMaxCtr l * (zSign ^ htTreeCost l * Y + ENNReal.ofReal x)) ≤
      ENNReal.ofReal (zSibR l * (zRr l * (zTr l * y + x))) := by
  have h1 : 0 ≤ zTr l * y := mul_nonneg (zTr_nonneg l) hy
  calc zSign ^ htSibCost l * (zSign ^ htMaxCtr l * (zSign ^ htTreeCost l * Y + ENNReal.ofReal x))
      ≤ ENNReal.ofReal (zSibR l) * (ENNReal.ofReal (zRr l) * (ENNReal.ofReal (zTr l) * ENNReal.ofReal y + ENNReal.ofReal x)) :=
        mul_le_mul' (zSib_le hl) (mul_le_mul' (zR_le hl) (add_le_add (mul_le_mul' (zT_le hl) hY) le_rfl))
    _ = ENNReal.ofReal (zSibR l * (zRr l * (zTr l * y + x))) := by
        rw [← ENNReal.ofReal_mul (zTr_nonneg l), ← ENNReal.ofReal_add h1 hx,
          ← ENNReal.ofReal_mul (zRr_nonneg l), ← ENNReal.ofReal_mul (zSibR_nonneg l)]

/-- Real mirror of `HB`. -/
noncomputable def hbR (L0 : Nat) : Nat → ℝ → ℝ
  | 0, _ => 1
  | rem + 1, x =>
      zSibR (D_LAYERS - (rem + 1)) *
      (if L0 ≤ D_LAYERS - (rem + 1) then
        Sr (D_LAYERS - (rem + 1)) * (zTr (D_LAYERS - (rem + 1)) * hbR L0 rem x) +
          zRr (D_LAYERS - (rem + 1)) * (1 / 2) ^ PR_BITS * x
      else zRr (D_LAYERS - (rem + 1)) * (zTr (D_LAYERS - (rem + 1)) * hbR L0 rem x + x))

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
      exact mul_nonneg (zSibR_nonneg _) (add_nonneg (mul_nonneg (Sr_nonneg _) (mul_nonneg (zTr_nonneg _) ih2))
        (mul_nonneg (mul_nonneg (zRr_nonneg _) (by positivity)) hx))
    · refine ⟨crude_step hl ih2 hx ih1, ?_⟩
      exact mul_nonneg (zSibR_nonneg _) (mul_nonneg (zRr_nonneg _) (add_nonneg (mul_nonneg (zTr_nonneg _) ih2) hx))

/-- Affine coefficients (exact): `hbR 0 4 x = a0 + b0 x` (fresh attempt), `hbR 2 4 x = a2 + b2 x` (danger). -/
noncomputable def a0R : ℝ := ((22209822669083444989751523886706504296784886805612393619256906184576505637 : ℝ) / 12207031250000000000000000000000000000000000000000000000000000000000000)
noncomputable def b0R : ℝ := ((64360910944847594576818145614395739947661125617672292910835599677 : ℝ) / 1638400000000000000000000000000000000000000000000000000000000000000000)
noncomputable def a2R : ℝ := ((870351702115649644037535913648356685423926022068526642073806776213 : ℝ) / 745058059692382812500000000000000000000000000000000000000000)
noncomputable def b2R : ℝ := ((665388109834704920455559658470772855323567159805275325862384173 : ℝ) / 100000000000000000000000000000000000000000000000000000000000)

theorem hbR0_eq (x : ℝ) : hbR 0 D_LAYERS x = a0R + b0R * x := by
  simp only [hbR, D_LAYERS, zSibR, Sr, zTr, zRr, PR_BITS, a0R, b0R]
  norm_num
  ring

theorem hbR2_eq (x : ℝ) : hbR 2 D_LAYERS x = a2R + b2R * x := by
  simp only [hbR, D_LAYERS, zSibR, Sr, zTr, zRr, PR_BITS, a2R, b2R]
  norm_num
  ring

theorem HB0_le {x : ℝ} (hx : 0 ≤ x) : HB 0 D_LAYERS (ENNReal.ofReal x) ≤ ENNReal.ofReal (a0R + b0R * x) := by
  rw [← hbR0_eq]; exact (HB_le_hbR 0 hx D_LAYERS le_rfl).1

theorem HB2_le {x : ℝ} (hx : 0 ≤ x) : HB 2 D_LAYERS (ENNReal.ofReal x) ≤ ENNReal.ofReal (a2R + b2R * x) := by
  rw [← hbR2_eq]; exact (HB_le_hbR 2 hx D_LAYERS le_rfl).1

end ShrincsGolfCandidate.Bgs4.Budgets
