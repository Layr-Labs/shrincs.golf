import ShrincsGolfCandidate.Bgs4.BudgetsSign

/-!
# `S = 2,874 B` SIGN budget: numeric constants (`9L5` butterfly, `K = 2300`, gate carry)

Gate carry: the per-attempt layer-`3` factor is `zSign^941 ≤ zrR^941 ≤ zTr 3` (`leafSkipM`), and the top table is a
pre-loop factor `zSign^394506 ≤ zTabR`.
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

noncomputable def zrR : ℝ := (80000237 : ℝ) / 80000000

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

noncomputable def zFr : ℝ := ((1008155899 : ℝ) / 1000000000 * 2 ^ 3)

theorem zF_le : zSign ^ BGS_SIGN_BLOCKS ≤ ENNReal.ofReal zFr := by
  unfold zFr
  exact zSign_pow_le BGS_SIGN_BLOCKS 3 3 _ (by norm_num) (by unfold BGS_SIGN_BLOCKS BUDGET_SIGN; norm_num)
    (by norm_num)

/-- `zSign^(htCostG l)` (gate carry: layer `3` is `leafSkipM`, `htCostG 3 = 941`, bounded through `zrR^941`). -/
noncomputable def zTr : Nat → ℝ
  | 0 => ((1789856283 : ℝ) / 1000000000 * 2 ^ 2)
  | 1 => ((1789856283 : ℝ) / 1000000000 * 2 ^ 2)
  | 2 => ((1090507733 : ℝ) / 1000000000 * 2 ^ 4)
  | _ => ((1002791599 : ℝ) / 1000000000)

noncomputable def zRr : Nat → ℝ
  | 0 => ((1120437753 : ℝ) / 1000000000 * 2 ^ 5)
  | 1 => ((1120437753 : ℝ) / 1000000000 * 2 ^ 5)
  | 2 => ((113390761 : ℝ) / 62500000 * 2 ^ 4)
  | _ => ((113390761 : ℝ) / 62500000 * 2 ^ 4)

theorem zrR_pow941_le : zrR ^ 941 ≤ (1002791599 : ℝ) / 1000000000 := by
  have h : (80000237 : ℕ) ^ 941 * 1000000000 ≤ 1002791599 * 80000000 ^ 941 := by decide +kernel
  unfold zrR
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem zT_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htCostG l ≤ ENNReal.ofReal (zTr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 2 215 _ (by norm_num) (by unfold htCostG BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 2 215 _ (by norm_num) (by unfold htCostG BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 4 32 _ (by norm_num) (by unfold htCostG BUDGET_SIGN; norm_num) (by norm_num)
  · show zSign ^ 941 ≤ ENNReal.ofReal ((1002791599 : ℝ) / 1000000000)
    calc zSign ^ 941 ≤ ENNReal.ofReal zrR ^ 941 := pow_le_pow_left₀ zero_le zSign_le_zr 941
      _ = ENNReal.ofReal (zrR ^ 941) := (ENNReal.ofReal_pow (by unfold zrR; norm_num) 941).symm
      _ ≤ ENNReal.ofReal ((1002791599 : ℝ) / 1000000000) := ENNReal.ofReal_le_ofReal zrR_pow941_le

/-- `zSign^394506 ≤ zTabR`: the gate-carry top table (`compBlocks_topTableM`), built once per sign call before the
    trial loop (the old per-attempt layer-`3` tree factor). -/
noncomputable def zTabR : ℝ := ((402622583 : ℝ) / 250000000 * 2 ^ 1)

theorem zTabR_nonneg : 0 ≤ zTabR := by unfold zTabR; norm_num

theorem zTab_le : zSign ^ TOP_TABLE_BLOCKS ≤ ENNReal.ofReal zTabR := by
  unfold zTabR
  exact zSign_pow_le TOP_TABLE_BLOCKS 1 176 _ (by norm_num) (by unfold TOP_TABLE_BLOCKS BUDGET_SIGN; norm_num)
    (by norm_num)

theorem zR_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 5 42 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 5 42 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 4 220 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)
  · exact zSign_pow_le _ 4 220 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num) (by norm_num)

theorem zTr_nonneg (l : Nat) : 0 ≤ zTr l := by unfold zTr; split <;> norm_num
theorem zRr_nonneg (l : Nat) : 0 ≤ zRr l := by unfold zRr; split <;> norm_num

noncomputable def Sr (l : Nat) : ℝ :=
  if l < 2 then (603953 : ℝ) / 500000 else (238649 : ℝ) / 200000

theorem Sr_nonneg (l : Nat) : 0 ≤ Sr l := by unfold Sr; split_ifs <;> norm_num

theorem htSf_eq (l : Nat) : htSf l = ENNReal.ofReal (Sr l) := by
  unfold htSf Sr
  split_ifs <;> rw [ENNReal.ofReal_div_of_pos (by norm_num)] <;> simp

noncomputable def fmR (l : Nat) : ℝ :=
  ((2 ^ 136 - N_ACC l : Nat) : ℝ) / 2 ^ 136

theorem failMass_decodeHWots_eq (l : Nat) : failMass (decodeHWots l) = ENNReal.ofReal (fmR l) := by
  rw [failMass_decodeHWots, fmR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

theorem fmR_nonneg (l : Nat) : 0 ≤ fmR l := by unfold fmR; positivity

theorem fmR_le_one (l : Nat) : fmR l ≤ 1 := by
  unfold fmR; rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le _ _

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

theorem fresh_step {l : Nat} (hl : l < D_LAYERS) {Y : ENNReal} {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hY : Y ≤ ENNReal.ofReal y) :
    htSf l * (zSign ^ htCostG l * Y) + (zSign * failMass (decodeHWots l)) ^ htMaxCtr l * ENNReal.ofReal x ≤
      ENNReal.ofReal (Sr l * (zTr l * y) + zRr l * (1 / 2) ^ 30 * x) := by
  have h1 : 0 ≤ zTr l * y := mul_nonneg (zTr_nonneg l) hy
  have h2 : 0 ≤ Sr l * (zTr l * y) := mul_nonneg (Sr_nonneg l) h1
  have h3 : 0 ≤ zRr l * (1 / 2) ^ 30 := mul_nonneg (zRr_nonneg l) (by norm_num)
  calc htSf l * (zSign ^ htCostG l * Y) + (zSign * failMass (decodeHWots l)) ^ htMaxCtr l * ENNReal.ofReal x
      ≤ ENNReal.ofReal (Sr l) * (ENNReal.ofReal (zTr l) * ENNReal.ofReal y) +
          ENNReal.ofReal (zRr l * (1 / 2) ^ 30) * ENNReal.ofReal x := by
        rw [htSf_eq]
        exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' (zT_le hl) hY)) (mul_le_mul' (Fl_le hl) le_rfl)
    _ = ENNReal.ofReal (Sr l * (zTr l * y) + zRr l * (1 / 2) ^ 30 * x) := by
        rw [← ENNReal.ofReal_mul (zTr_nonneg l), ← ENNReal.ofReal_mul (Sr_nonneg l), ← ENNReal.ofReal_mul h3,
          ← ENNReal.ofReal_add h2 (mul_nonneg h3 hx)]

theorem crude_step {l : Nat} (hl : l < D_LAYERS) {Y : ENNReal} {y x : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hY : Y ≤ ENNReal.ofReal y) :
    zSign ^ htMaxCtr l * (zSign ^ htCostG l * Y + ENNReal.ofReal x) ≤
      ENNReal.ofReal (zRr l * (zTr l * y + x)) := by
  have h1 : 0 ≤ zTr l * y := mul_nonneg (zTr_nonneg l) hy
  calc zSign ^ htMaxCtr l * (zSign ^ htCostG l * Y + ENNReal.ofReal x)
      ≤ ENNReal.ofReal (zRr l) * (ENNReal.ofReal (zTr l) * ENNReal.ofReal y + ENNReal.ofReal x) :=
        mul_le_mul' (zR_le hl) (add_le_add (mul_le_mul' (zT_le hl) hY) le_rfl)
    _ = ENNReal.ofReal (zRr l * (zTr l * y + x)) := by
        rw [← ENNReal.ofReal_mul (zTr_nonneg l), ← ENNReal.ofReal_add h1 hx,
          ← ENNReal.ofReal_mul (zRr_nonneg l)]

noncomputable def a0R : ℝ := ((72778195163058912664879396013015277008432915222973391115667 : ℝ) / 39062500000000000000000000000000000000000000000000000000)
noncomputable def b0R : ℝ := ((36403466093037927959989799325197053878110128242141837 : ℝ) / 819200000000000000000000000000000000000000000000000000000)
noncomputable def a2R : ℝ := ((250478505463839870882394376733462905975725946191041311551487672067 : ℝ) / 152587890625000000000000000000000000000000000000000000000000)
noncomputable def b2R : ℝ := ((29566095160807759453337143515082250067681113749265670351673662237 : ℝ) / 3200000000000000000000000000000000000000000000000000000000000)

noncomputable def hbR (L0 : Nat) : Nat → ℝ → ℝ
  | 0, _ => 1
  | rem + 1, x =>
      if L0 ≤ D_LAYERS - (rem + 1) then
        Sr (D_LAYERS - (rem + 1)) * (zTr (D_LAYERS - (rem + 1)) * hbR L0 rem x) +
          zRr (D_LAYERS - (rem + 1)) * (1 / 2) ^ 30 * x
      else zRr (D_LAYERS - (rem + 1)) * (zTr (D_LAYERS - (rem + 1)) * hbR L0 rem x + x)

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
      exact add_nonneg (mul_nonneg (Sr_nonneg _) (mul_nonneg (zTr_nonneg _) ih2))
        (mul_nonneg (mul_nonneg (zRr_nonneg _) (by norm_num)) hx)
    · refine ⟨crude_step hl ih2 hx ih1, ?_⟩
      exact mul_nonneg (zRr_nonneg _) (add_nonneg (mul_nonneg (zTr_nonneg _) ih2) hx)

theorem hbR0_eq (x : ℝ) : hbR 0 D_LAYERS x = a0R + b0R * x := by
  simp only [hbR, D_LAYERS, Sr, zTr, zRr, a0R, b0R]
  norm_num
  ring

theorem hbR2_eq (x : ℝ) : hbR 2 D_LAYERS x = a2R + b2R * x := by
  simp only [hbR, D_LAYERS, Sr, zTr, zRr, a2R, b2R]
  norm_num
  ring

theorem HB0_le {x : ℝ} (hx : 0 ≤ x) : HB 0 D_LAYERS (ENNReal.ofReal x) ≤ ENNReal.ofReal (a0R + b0R * x) := by
  rw [← hbR0_eq]; exact (HB_le_hbR 0 hx D_LAYERS le_rfl).1

theorem HB2_le {x : ℝ} (hx : 0 ≤ x) : HB 2 D_LAYERS (ENNReal.ofReal x) ≤ ENNReal.ofReal (a2R + b2R * x) := by
  rw [← hbR2_eq]; exact (HB_le_hbR 2 hx D_LAYERS le_rfl).1

end ShrincsGolfCandidate.Bgs4.Budgets
