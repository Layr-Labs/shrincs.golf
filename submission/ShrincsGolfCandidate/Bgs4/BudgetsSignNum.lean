import ShrincsGolfCandidate.Bgs4.BudgetsSign

/-!
# `S = 2,887 B` SIGN budget: numeric constants

Rational upper bounds of the exponential-moment factors used by `BudgetsSign`:
`zSign^n ≤ s · 2^ip` from `16 n / BUDGET_SIGN ≤ ip + fa/1024` and `2^fa ≤ s^1024` (`zSign_pow_le`, certified via
10-step binary squaring `pow1024_ge_of_sq10`); exact search factors `htSf` (`hSf_all`);
`(z · fm_l)^range_l ≤ zSign^range_l · 2^(-htPrBits l)` (`Fl_le`, from `ht_range_fail`);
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

private theorem sq_step {a b : ℝ} {e k m : Nat} (hb : 0 ≤ b) (h : (2 : ℝ) ^ e * b ≤ a ^ 2)
    (hm : (2 : ℝ) ^ m ≤ b ^ (2 ^ k)) :
    (2 : ℝ) ^ (e * 2 ^ k + m) ≤ a ^ (2 ^ (k + 1)) := by
  have h1 : ((2 : ℝ) ^ e * b) ^ (2 ^ k) ≤ (a ^ 2) ^ (2 ^ k) :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) hb) h (2 ^ k)
  rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at h1
  calc (2 : ℝ) ^ (e * 2 ^ k + m) = (2 : ℝ) ^ (e * 2 ^ k) * (2 : ℝ) ^ m := pow_add _ _ _
    _ ≤ (2 : ℝ) ^ (e * 2 ^ k) * b ^ (2 ^ k) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ a ^ (2 ^ (k + 1)) := h1

private theorem pow1024_ge_of_sq10 {fa : Nat} {x0 : ℝ}
    (b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 : Nat)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ)
    (hfa : fa = b9 * 512 + (b8 * 256 + (b7 * 128 + (b6 * 64 + (b5 * 32 +
      (b4 * 16 + (b3 * 8 + (b2 * 4 + (b1 * 2 + b0)))))))))
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) (hx5 : 0 ≤ x5)
    (hx6 : 0 ≤ x6) (hx7 : 0 ≤ x7) (hx8 : 0 ≤ x8) (hx9 : 0 ≤ x9)
    (s0 : (2 : ℝ) ^ b9 * x1 ≤ x0 ^ 2)
    (s1 : (2 : ℝ) ^ b8 * x2 ≤ x1 ^ 2)
    (s2 : (2 : ℝ) ^ b7 * x3 ≤ x2 ^ 2)
    (s3 : (2 : ℝ) ^ b6 * x4 ≤ x3 ^ 2)
    (s4 : (2 : ℝ) ^ b5 * x5 ≤ x4 ^ 2)
    (s5 : (2 : ℝ) ^ b4 * x6 ≤ x5 ^ 2)
    (s6 : (2 : ℝ) ^ b3 * x7 ≤ x6 ^ 2)
    (s7 : (2 : ℝ) ^ b2 * x8 ≤ x7 ^ 2)
    (s8 : (2 : ℝ) ^ b1 * x9 ≤ x8 ^ 2)
    (s9 : (2 : ℝ) ^ b0 * 1 ≤ x9 ^ 2) :
    (2 : ℝ) ^ fa ≤ x0 ^ 1024 := by
  have h9 : (2 : ℝ) ^ b0 ≤ x9 ^ (2 ^ 1) := by simpa using s9
  have h8 := sq_step (k := 1) hx9 s8 h9
  have h7 := sq_step (k := 2) hx8 s7 h8
  have h6 := sq_step (k := 3) hx7 s6 h7
  have h5 := sq_step (k := 4) hx6 s5 h6
  have h4 := sq_step (k := 5) hx5 s4 h5
  have h3 := sq_step (k := 6) hx4 s3 h4
  have h2 := sq_step (k := 7) hx3 s2 h3
  have h1 := sq_step (k := 8) hx2 s1 h2
  have h0 := sq_step (k := 9) hx1 s0 h1
  rw [hfa]
  simpa using h0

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

/-- `zSign^(1 + KEYGEN_PAD_BLOCKS)` (upfront `wirePrfMsg` + `buildL3CacheM`, `394,508` blocks). -/
noncomputable def zL3r : ℝ := ((1608311521 : ℝ) / 1000000000 * 2 ^ 1)

theorem zL3r_nonneg : 0 ≤ zL3r := by unfold zL3r; norm_num

theorem zL3_le : zSign ^ (1 + KEYGEN_PAD_BLOCKS) ≤ ENNReal.ofReal zL3r := by
  unfold zL3r
  exact zSign_pow_le (1 + KEYGEN_PAD_BLOCKS) 1 702 _ (by norm_num)
    (by unfold KEYGEN_PAD_BLOCKS BUDGET_SIGN; norm_num)
    (pow1024_ge_of_sq10 1 0 1 0 1 1 1 1 1 0
      (6466664871453 / 5000000000000)
      (16727101823873 / 10000000000000)
      (1398979677131 / 1000000000000)
      (3914288274051 / 2000000000000)
      (9576032932733 / 5000000000000)
      (18340081345757 / 10000000000000)
      (16817929188449 / 10000000000000)
      (1767767138673 / 1250000000000)
      (1000000210103 / 1000000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- `zSign^F` (forest, `F = 684,462`). -/
noncomputable def zFr : ℝ := ((379685443 : ℝ) / 200000000 * 2 ^ 2)

theorem zF_le : zSign ^ BGS_SIGN_BLOCKS ≤ ENNReal.ofReal zFr := by
  unfold zFr
  exact zSign_pow_le BGS_SIGN_BLOCKS 2 947 _ (by norm_num)
    (by unfold BGS_SIGN_BLOCKS BUDGET_SIGN; norm_num)
    (pow1024_ge_of_sq10 1 1 1 0 1 1 0 0 1 1
      (18020129453263 / 10000000000000)
      (16236253275617 / 10000000000000)
      (13180796021499 / 10000000000000)
      (4343334594009 / 2500000000000)
      (3772911079103 / 2500000000000)
      (5693943204327 / 5000000000000)
      (324209892141 / 250000000000)
      (4204482166483 / 2500000000000)
      (7071068115309 / 5000000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- `zSign^(htTreeCost l)` (`[664062, 664062, 964606, 941]`). -/
noncomputable def zTr : Nat → ℝ
  | 0 => ((1787434809 : ℝ) / 1000000000 * 2 ^ 2)
  | 1 => ((1787434809 : ℝ) / 1000000000 * 2 ^ 2)
  | 2 => ((1088295481 : ℝ) / 1000000000 * 2 ^ 4)
  | _ => ((501695121 : ℝ) / 500000000)

/-- `zSign^(htMaxCtr l)` (`[541397, 609072, 771026, 981306]`). -/
noncomputable def zRr : Nat → ℝ
  | 0 => ((1242698713 : ℝ) / 1000000000 * 2 ^ 2)
  | 1 => ((379596623 : ℝ) / 250000000 * 2 ^ 2)
  | 2 => ((1226818541 : ℝ) / 1000000000 * 2 ^ 3)
  | _ => ((1143423127 : ℝ) / 1000000000 * 2 ^ 4)

private theorem root_zT0 : (2 : ℝ) ^ 858 ≤ ((1787434809 : ℝ) / 1000000000) ^ 1024 :=
  pow1024_ge_of_sq10 1 1 0 1 0 1 1 0 1 0
      (3993653995531 / 2500000000000)
      (797463611801 / 625000000000)
      (3256054846191 / 2000000000000)
      (6626183225877 / 5000000000000)
      (17562521657157 / 10000000000000)
      (3084421669581 / 2000000000000)
      (5946035647363 / 5000000000000)
      (3535533991971 / 2500000000000)
      (2000000097341 / 2000000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem root_zT2 : (2 : ℝ) ^ 125 ≤ ((1088295481 : ℝ) / 1000000000) ^ 1024 :=
  pow1024_ge_of_sq10 0 0 0 1 1 1 1 1 0 1
      (236877410793 / 200000000000)
      (7013863467999 / 5000000000000)
      (4919428074773 / 2500000000000)
      (19360618066291 / 10000000000000)
      (18741676595439 / 10000000000000)
      (17562522080401 / 10000000000000)
      (3855527272807 / 2500000000000)
      (5946036220543 / 5000000000000)
      (14142138694403 / 10000000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem root_zT3 : (2 : ℝ) ^ 5 ≤ ((501695121 : ℝ) / 500000000) ^ 1024 :=
  pow1024_ge_of_sq10 0 0 0 0 0 0 0 1 0 1
      (78655623261 / 78125000000)
      (633518804027 / 625000000000)
      (2568614880357 / 2500000000000)
      (5278225922873 / 5000000000000)
      (2228773511431 / 2000000000000)
      (12418578413141 / 10000000000000)
      (15422108980333 / 10000000000000)
      (11892072270063 / 10000000000000)
      (353553457191 / 250000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem zT_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htTreeCost l ≤ ENNReal.ofReal (zTr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 2 858 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num) root_zT0
  · exact zSign_pow_le _ 2 858 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num) root_zT0
  · exact zSign_pow_le _ 4 125 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num) root_zT2
  · have h1 : zSign ^ htTreeCost 3 ≤ ENNReal.ofReal ((501695121 : ℝ) / 500000000 * 2 ^ 0) :=
      zSign_pow_le _ 0 5 _ (by norm_num) (by unfold htTreeCost BUDGET_SIGN; norm_num) root_zT3
    simpa [zTr] using h1

/-- `zSign^(htSibCost l)` (`htSibCost = [1296, 1296, 941, 0]`). -/
noncomputable def zSibR : Nat → ℝ
  | 0 => ((251017417 : ℝ) / 250000000)
  | 1 => ((251017417 : ℝ) / 250000000)
  | 2 => ((501695121 : ℝ) / 500000000)
  | _ => 1

theorem zSibR_nonneg (l : Nat) : 0 ≤ zSibR l := by unfold zSibR; split <;> norm_num

private theorem root_zS0 : (2 : ℝ) ^ 6 ≤ ((251017417 : ℝ) / 250000000) ^ 1024 :=
  pow1024_ge_of_sq10 0 0 0 0 0 0 0 1 1 0
      (1260194872747 / 1250000000000)
      (5081891575353 / 5000000000000)
      (10330248793457 / 10000000000000)
      (10671404013471 / 10000000000000)
      (711742897617 / 625000000000)
      (12968395579091 / 10000000000000)
      (8408964194789 / 5000000000000)
      (1767766970731 / 1250000000000)
      (10000000200983 / 10000000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem zSib_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htSibCost l ≤ ENNReal.ofReal (zSibR l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have h1 := zSign_pow_le (htSibCost 0) 0 6 (zSibR 0) (zSibR_nonneg 0)
      (by unfold htSibCost htMerged htLeafBlocks BUDGET_SIGN; norm_num) (by unfold zSibR; exact root_zS0)
    simpa using h1
  · have h1 := zSign_pow_le (htSibCost 1) 0 6 (zSibR 1) (zSibR_nonneg 1)
      (by unfold htSibCost htMerged htLeafBlocks BUDGET_SIGN; norm_num) (by unfold zSibR; exact root_zS0)
    simpa using h1
  · have h1 := zSign_pow_le (htSibCost 2) 0 5 (zSibR 2) (zSibR_nonneg 2)
      (by unfold htSibCost htMerged htLeafBlocks BUDGET_SIGN; norm_num) (by unfold zSibR; exact root_zT3)
    simpa using h1
  · simp [htSibCost, htMerged, zSibR]

theorem zR_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le _ 2 321 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num)
      (pow1024_ge_of_sq10 0 1 0 1 0 0 0 0 0 1
      (7721500456459 / 5000000000000)
      (11924313859819 / 10000000000000)
      (14218926102747 / 10000000000000)
      (1263611621971 / 1250000000000)
      (10218971719553 / 10000000000000)
      (5221369150251 / 5000000000000)
      (10905078321277 / 10000000000000)
      (5946036659659 / 5000000000000)
      (14142140783203 / 10000000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact zSign_pow_le _ 2 617 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num)
      (pow1024_ge_of_sq10 1 0 0 1 1 0 1 0 0 1
      (144093596193 / 125000000000)
      (3322074314213 / 2500000000000)
      (8828942199323 / 5000000000000)
      (15590044071797 / 10000000000000)
      (3038118427007 / 2500000000000)
      (14768261722431 / 10000000000000)
      (10905077715111 / 10000000000000)
      (11892071997261 / 10000000000000)
      (14142137638803 / 10000000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact zSign_pow_le _ 3 302 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num)
      (pow1024_ge_of_sq10 0 1 0 0 1 0 1 1 1 0
      (15050837325413 / 10000000000000)
      (5663192604901 / 5000000000000)
      (6414350096041 / 5000000000000)
      (2057194357729 / 1250000000000)
      (1354255560151 / 1000000000000)
      (9170040610999 / 5000000000000)
      (8408964480737 / 5000000000000)
      (14142136727659 / 10000000000000)
      (1000000156119 / 1000000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact zSign_pow_le _ 4 198 _ (by norm_num) (by unfold htMaxCtr htRadix BUDGET_SIGN; norm_num)
      (pow1024_ge_of_sq10 0 0 1 1 0 0 0 1 1 0
      (817135279599 / 625000000000)
      (2136672208529 / 1250000000000)
      (45653681267 / 31250000000)
      (10671404099731 / 10000000000000)
      (455515461839 / 400000000000)
      (12968395998399 / 10000000000000)
      (16817929477129 / 10000000000000)
      (3535534398721 / 2500000000000)
      (10000002787631 / 10000000000000)
      (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem zTr_nonneg (l : Nat) : 0 ≤ zTr l := by unfold zTr; split <;> norm_num
theorem zRr_nonneg (l : Nat) : 0 ≤ zRr l := by unfold zRr; split <;> norm_num

/-- Exact search factors. -/
noncomputable def Sr (l : Nat) : ℝ := if l < 2 then 1169070633 / 1000000000 else 14702219 / 12500000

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
    (zSign * failMass (decodeHWotsTarget l 0)) ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l * (1 / 2) ^ htPrBits l) := by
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
      ENNReal.ofReal (zSibR l * (Sr l * (zTr l * y) + zRr l * (1 / 2) ^ htPrBits l * x)) := by
  have h1 : 0 ≤ zTr l * y := mul_nonneg (zTr_nonneg l) hy
  have h2 : 0 ≤ Sr l * (zTr l * y) := mul_nonneg (Sr_nonneg l) h1
  have h3 : 0 ≤ zRr l * (1 / 2) ^ htPrBits l := mul_nonneg (zRr_nonneg l) (by positivity)
  calc zSign ^ htSibCost l * (htSf l * (zSign ^ htTreeCost l * Y) +
        (zSign * failMass (decodeHWotsTarget l 0)) ^ htMaxCtr l * ENNReal.ofReal x)
      ≤ ENNReal.ofReal (zSibR l) * (ENNReal.ofReal (Sr l) * (ENNReal.ofReal (zTr l) * ENNReal.ofReal y) +
          ENNReal.ofReal (zRr l * (1 / 2) ^ htPrBits l) * ENNReal.ofReal x) := by
        rw [htSf_eq]
        exact mul_le_mul' (zSib_le hl)
          (add_le_add (mul_le_mul' le_rfl (mul_le_mul' (zT_le hl) hY)) (mul_le_mul' (Fl_le hl) le_rfl))
    _ = ENNReal.ofReal (zSibR l * (Sr l * (zTr l * y) + zRr l * (1 / 2) ^ htPrBits l * x)) := by
        rw [← ENNReal.ofReal_mul (zTr_nonneg l), ← ENNReal.ofReal_mul (Sr_nonneg l), ← ENNReal.ofReal_mul h3,
          ← ENNReal.ofReal_add h2 (mul_nonneg h3 hx), ← ENNReal.ofReal_mul (zSibR_nonneg l)]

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
          zRr (D_LAYERS - (rem + 1)) * (1 / 2) ^ htPrBits (D_LAYERS - (rem + 1)) * x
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
noncomputable def a0R : ℝ := ((16290784306741460993759069560798892376566680294836306686583907521021890803671135219478212834081 : ℝ) / 9536743164062500000000000000000000000000000000000000000000000000000000000000000000000000000)
noncomputable def b0R : ℝ := ((13706650896267354264205353952642369614015758605958722103254747540957164958926947681764213 : ℝ) / 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
noncomputable def a2R : ℝ := ((5622748778766936618141625368397935512758071818456408941381598855792524459625723412522940592871 : ℝ) / 149011611938476562500000000000000000000000000000000000000000000000000000000000000000000000)
noncomputable def b2R : ℝ := ((89044188001035447694807548579326730916558502915472361049504007515197510236456471368072472883 : ℝ) / 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

theorem hbR0_eq (x : ℝ) : hbR 0 D_LAYERS x = a0R + b0R * x := by
  simp only [hbR, D_LAYERS, zSibR, Sr, zTr, zRr, htPrBits, a0R, b0R]
  norm_num
  ring

theorem hbR2_eq (x : ℝ) : hbR 2 D_LAYERS x = a2R + b2R * x := by
  simp only [hbR, D_LAYERS, zSibR, Sr, zTr, zRr, htPrBits, a2R, b2R]
  norm_num
  ring

theorem HB0_le {x : ℝ} (hx : 0 ≤ x) : HB 0 D_LAYERS (ENNReal.ofReal x) ≤ ENNReal.ofReal (a0R + b0R * x) := by
  rw [← hbR0_eq]; exact (HB_le_hbR 0 hx D_LAYERS le_rfl).1

theorem HB2_le {x : ℝ} (hx : 0 ≤ x) : HB 2 D_LAYERS (ENNReal.ofReal x) ≤ ENNReal.ofReal (a2R + b2R * x) := by
  rw [← hbR2_eq]; exact (HB_le_hbR 2 hx D_LAYERS le_rfl).1

end ShrincsGolfCandidate.Bgs4.Budgets
