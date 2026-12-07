import ShrincsGolfCandidate.M167_2832.BudgetsQueries

/-!
# `M167_2832` SIGN Compression Moment Budget (`BudgetsSign.lean`)

Proves `V_signIdeal_le : ∀ sk msg, V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16`, i.e.,
`E_RO[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for `signIdeal` (`MemoPR` on `badL3`, `badL2`
with `REJ_CAP = 19`).

Because `REJ_CAP = 19` terminates the loop after at most 20 rejections (`Ujt 20 = 1`),
the contracting integer potential `Ujt : Nat → Nat` (`Ujt 0 = 20,365`, ..., `Ujt 19 = 21,710`,
`Ujt 20 = 1`) closes all 20 levels by a single `decide +kernel` check with ZERO growing regime,
giving `zSign^(388894 + 1) · Ujt 0 ≤ 64,452 < 65,536 = 2^16`.
-/

namespace ShrincsGolfCandidate.M167_2832.Budgets

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.BudgetWitnesses
open ShrincsGolfCandidate.M167_2832.WotsSkip (SKIP_K)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
-- the 1/1024-bit `zSign_pow_le` witnesses carry exponents up to 1024 (Nat literal folding during unification)
set_option exponentiation.threshold 2048
set_option linter.constructorNameAsVariable false

/-! ### 1. Numeric Rational Upper Bounds from `BudgetWitnesses` -/

noncomputable def zL3r : ℝ := ((zL3Pre_SN : ℝ) / zL3Pre_SD * 2 ^ zL3Pre_IP) * zrR
noncomputable def zFr : ℝ := (zFr_SN : ℝ) / zFr_SD * 2 ^ zFr_IP

noncomputable def zSibR (l : Nat) : ℝ := if l < 3 then (1006 : ℝ) / 1000 else 1

noncomputable def zTr : Nat → ℝ
  | 0 => (zTr0_SN : ℝ) / zTr0_SD * 2 ^ zTr0_IP
  | 1 => (zTr1_SN : ℝ) / zTr1_SD * 2 ^ zTr1_IP
  | 2 => (zTr2_SN : ℝ) / zTr2_SD * 2 ^ zTr2_IP
  | _ => (zTr3_SN : ℝ) / zTr3_SD * 2 ^ zTr3_IP

noncomputable def zRr : Nat → ℝ
  | 0 => (zRr0_SN : ℝ) / zRr0_SD * 2 ^ zRr0_IP
  | 1 => (zRr1_SN : ℝ) / zRr1_SD * 2 ^ zRr1_IP
  | 2 => (zRr2_SN : ℝ) / zRr2_SD * 2 ^ zRr2_IP
  | _ => (zRr3_SN : ℝ) / zRr3_SD * 2 ^ zRr3_IP

noncomputable def Sr : Nat → ℝ
  | 2 => (SR2_NUM : ℝ) / SR2_DEN
  | _ => (SR0_NUM : ℝ) / SR0_DEN

noncomputable def htSf (l : Nat) : ENNReal := ENNReal.ofReal (Sr l)

theorem zL3r_nonneg : 0 ≤ zL3r := by unfold zL3r; have := zrR_nonneg; positivity
theorem zFr_nonneg : 0 ≤ zFr := by unfold zFr; positivity
theorem zSibR_nonneg (l : Nat) : 0 ≤ zSibR l := by unfold zSibR; split_ifs <;> positivity
theorem zTr_nonneg (l : Nat) : 0 ≤ zTr l := by rcases l with _ | _ | _ | k <;> simp only [zTr] <;> positivity
theorem zRr_nonneg (l : Nat) : 0 ≤ zRr l := by rcases l with _ | _ | _ | k <;> simp only [zRr] <;> positivity
theorem Sr_nonneg (l : Nat) : 0 ≤ Sr l := by rcases l with _ | _ | _ | k <;> simp only [Sr] <;> positivity

theorem zL3_le : zSign ^ (388894 + 1) ≤ ENNReal.ofReal zL3r := by
  rw [pow_succ, zL3r, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (zSign_pow_le zL3Pre_N zL3Pre_IP zL3Pre_FA zL3Pre_SN zL3Pre_SD (by decide)
    zL3Pre_pow_ok.1 zL3Pre_pow_ok.2) zSign_le_zr

theorem zF_le : zSign ^ BGS_SIGN_BLOCKS ≤ ENNReal.ofReal zFr := by
  have hle : zSign ^ BGS_SIGN_BLOCKS ≤ zSign ^ zFr_N :=
    pow_le_pow_right₀ one_le_zSign (by decide)
  exact hle.trans (zSign_pow_le zFr_N zFr_IP zFr_FA zFr_SN zFr_SD (by decide)
    zFr_pow_ok.1 zFr_pow_ok.2)

theorem zSib_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htSibCost l ≤ ENNReal.ofReal (zSibR l) := by
  have h1130 : 16 * 1130 * 1024 ≤ (1024 * 0 + 5) * BUDGET_SIGN ∧ 2 ^ 5 * 1000 ^ 1024 ≤ 1006 ^ 1024 := by
    decide +kernel
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hle : zSign ^ htSibCost 0 ≤ zSign ^ 1130 := pow_le_pow_right₀ one_le_zSign (by decide)
    exact hle.trans (by simpa [zSibR] using zSign_pow_le 1130 0 5 1006 1000 (by decide) h1130.1 h1130.2)
  · have hle : zSign ^ htSibCost 1 ≤ zSign ^ 1130 := pow_le_pow_right₀ one_le_zSign (by decide)
    exact hle.trans (by simpa [zSibR] using zSign_pow_le 1130 0 5 1006 1000 (by decide) h1130.1 h1130.2)
  · have hle : zSign ^ htSibCost 2 ≤ zSign ^ 1130 := pow_le_pow_right₀ one_le_zSign (by decide)
    exact hle.trans (by simpa [zSibR] using zSign_pow_le 1130 0 5 1006 1000 (by decide) h1130.1 h1130.2)
  · simp [htSibCost, zSibR]

theorem zSibTree_le {l : Nat} (hl : l < D_LAYERS) :
    zSign ^ (htSibCost l + htTreeCost l) ≤ ENNReal.ofReal (zTr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le zTr0_N zTr0_IP zTr0_FA zTr0_SN zTr0_SD (by decide) zTr0_pow_ok.1 zTr0_pow_ok.2
  · exact zSign_pow_le zTr1_N zTr1_IP zTr1_FA zTr1_SN zTr1_SD (by decide) zTr1_pow_ok.1 zTr1_pow_ok.2
  · exact zSign_pow_le zTr2_N zTr2_IP zTr2_FA zTr2_SN zTr2_SD (by decide) zTr2_pow_ok.1 zTr2_pow_ok.2
  · exact zSign_pow_le zTr3_N zTr3_IP zTr3_FA zTr3_SN zTr3_SD (by decide) zTr3_pow_ok.1 zTr3_pow_ok.2

theorem zR_le {l : Nat} (hl : l < D_LAYERS) : zSign ^ htMaxCtr l ≤ ENNReal.ofReal (zRr l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zSign_pow_le zRr0_N zRr0_IP zRr0_FA zRr0_SN zRr0_SD (by decide) zRr0_pow_ok.1 zRr0_pow_ok.2
  · exact zSign_pow_le zRr1_N zRr1_IP zRr1_FA zRr1_SN zRr1_SD (by decide) zRr1_pow_ok.1 zRr1_pow_ok.2
  · exact zSign_pow_le zRr2_N zRr2_IP zRr2_FA zRr2_SN zRr2_SD (by decide) zRr2_pow_ok.1 zRr2_pow_ok.2
  · exact zSign_pow_le zRr3_N zRr3_IP zRr3_FA zRr3_SN zRr3_SD (by decide) zRr3_pow_ok.1 zRr3_pow_ok.2

noncomputable def fmR (l : Nat) : ℝ := ((2 ^ 144 - N_ACC l : Nat) : ℝ) / 2 ^ 144

theorem fmR_nonneg (l : Nat) : 0 ≤ fmR l := by unfold fmR; positivity

theorem failMass_decodeHWotsTarget_eq (l : Nat) :
    failMass (decodeHWotsTarget l 0) = ENNReal.ofReal (fmR l) := by
  rw [failMass_decodeHWotsTarget_zero, fmR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

theorem htSf_step {l : Nat} (hl : l < D_LAYERS) :
    zSign * ((1 - failMass (decodeHWotsTarget l 0)) + failMass (decodeHWotsTarget l 0) * htSf l) ≤ htSf l := by
  have hle := N_ACC_le l
  have h1 : 1 - failMass (decodeHWotsTarget l 0) = ENNReal.ofReal ((N_ACC l : ℝ) / 2 ^ 144) := by
    rw [failMass_decodeHWotsTarget_eq]
    symm
    refine ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.ofReal_add (by positivity) (fmR_nonneg l)]
    have hsum : (N_ACC l : ℝ) / 2 ^ 144 + fmR l = 1 := by
      unfold fmR
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hsum, ENNReal.ofReal_one]
  rw [h1, failMass_decodeHWotsTarget_eq, htSf]
  refine (mul_le_mul' zSign_le_zr le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (fmR_nonneg l), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (fmR_nonneg l) (Sr_nonneg l)),
    ← ENNReal.ofReal_mul zrR_nonneg]
  apply ENNReal.ofReal_le_ofReal
  set sn : Nat := if l = 2 then SR2_NUM else SR0_NUM
  set sd : Nat := if l = 2 then SR2_DEN else SR0_DEN
  have hSr : Sr l = (sn : ℝ) / (sd : ℝ) := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [Sr, sn, sd]
  have hsdPos : (0 : ℝ) < (sd : ℝ) := by
    dsimp [sd]; split_ifs <;> positivity
  have hnat : ZR_NUM * (N_ACC l * sd + (2 ^ 144 - N_ACC l) * sn) ≤ ZR_DEN * 2 ^ 144 * sn := by
    dsimp [sn, sd]
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide +kernel
  have hR : ((ZR_NUM * (N_ACC l * sd + (2 ^ 144 - N_ACC l) * sn) : Nat) : ℝ) ≤
      ((ZR_DEN * 2 ^ 144 * sn : Nat) : ℝ) := by
    exact_mod_cast hnat
  rw [hSr]
  unfold zrR fmR
  have hDpos : (0 : ℝ) < (ZR_DEN : ℝ) * 2 ^ 144 * (sd : ℝ) := by unfold ZR_DEN; positivity
  rw [← mul_le_mul_iff_left₀ hDpos]
  have hlhs : ((ZR_NUM : ℝ) / ZR_DEN * ((N_ACC l : ℝ) / 2 ^ 144 +
      ((2 ^ 144 - N_ACC l : Nat) : ℝ) / 2 ^ 144 * ((sn : ℝ) / sd))) * ((ZR_DEN : ℝ) * 2 ^ 144 * sd) =
      ((ZR_NUM * (N_ACC l * sd + (2 ^ 144 - N_ACC l) * sn) : Nat) : ℝ) := by
    have h1' : (ZR_DEN : ℝ) ≠ 0 := by unfold ZR_DEN; positivity
    have h2' : (sd : ℝ) ≠ 0 := hsdPos.ne'
    push_cast; field_simp
  have hrhs : ((sn : ℝ) / sd) * ((ZR_DEN : ℝ) * 2 ^ 144 * sd) =
      ((ZR_DEN * 2 ^ 144 * sn : Nat) : ℝ) := by
    have h2' : (sd : ℝ) ≠ 0 := hsdPos.ne'
    push_cast; field_simp; ring
  rw [hlhs, hrhs]
  exact hR

theorem Fl_le {l : Nat} (hl : l < D_LAYERS) :
    zSign ^ htSibCost l * (zSign * failMass (decodeHWotsTarget l 0)) ^ htMaxCtr l ≤
      ENNReal.ofReal (zSibR l * zRr l * (1 / 2) ^ htPrBits l) := by
  rw [mul_pow, ENNReal.ofReal_mul (mul_nonneg (zSibR_nonneg l) (zRr_nonneg l)),
    ENNReal.ofReal_mul (zSibR_nonneg l), failMass_decodeHWotsTarget_eq,
    ← ENNReal.ofReal_pow (fmR_nonneg l), ← mul_assoc]
  exact mul_le_mul' (mul_le_mul' (zSib_le hl) (zR_le hl)) (ENNReal.ofReal_le_ofReal (ht_range_fail l hl))

/-! ### 1b. PIS-2 skip rule B (`SKIP_K = 6`): signer fail mass, skipped-hit ratio, capped search -/

/-- Signer-accept count (skip-filtered codewords) of layer `l` out of `2^144`. -/
def nAccS (l : Nat) : Nat := K_HIT_144 * WotsSkip.N_SKIP l

theorem nAccS_le (l : Nat) : nAccS l ≤ 2 ^ 144 := by
  have h1 : K_HIT_144 * WotsSkip.N_SKIP l ≤ K_HIT_144 * N_HTX l :=
    Nat.mul_le_mul_left _ (WotsSkip.nSkip_le_nHtx l)
  have h2 : K_HIT_144 * N_HTX l ≤ K_HIT_144 * htCarryT l * N_HTX l := by
    rw [Nat.mul_assoc, Nat.mul_comm (htCarryT l), ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (htCarryT_pos l)
  have h3 := wots_x144_cap l
  unfold nAccS; omega

/-- Exact fail mass of the signer decoder (filed target decoder at carry `c`, then `skipOK`). -/
theorem failMass_decodeHWotsTargetS (l c : Nat) (hc : c < htCarryT l) :
    failMass (WotsSkip.filterOk (decodeHWotsTarget l c) (WotsSkip.skipOK l)) =
      ((2 ^ 144 - nAccS l : Nat) : ENNReal) / 2 ^ 144 := by
  have hcard : Fintype.card {u : BitVec 256 //
      WotsSkip.filterOk (decodeHWotsTarget l c) (WotsSkip.skipOK l) u = none} = (2 ^ 144 - nAccS l) * 2 ^ 112 := by
    have hadd := card_decode_none_add_some (WotsSkip.filterOk (decodeHWotsTarget l c) (WotsSkip.skipOK l))
    have hsome : Fintype.card {u : BitVec 256 //
        (WotsSkip.filterOk (decodeHWotsTarget l c) (WotsSkip.skipOK l) u).isSome = true} = nAccS l * 2 ^ 112 := by
      have h0 := WotsSkip.card_decodeHWotsTargetS_some l c hc
      rw [← Fintype.card_subtype] at h0
      exact (Fintype.card_congr (Equiv.refl _)).trans h0
    rw [hsome] at hadd
    have hle : nAccS l ≤ 2 ^ 144 := nAccS_le l
    have hmul : (2 ^ 144 - nAccS l) * 2 ^ 112 + nAccS l * 2 ^ 112 = 2 ^ 256 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle, ← pow_add]
    exact Nat.add_right_cancel (hadd.trans hmul.symm)
  rw [failMass_eq_card_subtype, hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 144 * (2 : ENNReal) ^ 112 := by rw [← pow_add]
  rw [h2, ENNReal.mul_div_mul_right _ _ (ENNReal.pow_ne_zero (by norm_num) _)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

noncomputable def fmSR (l : Nat) : ℝ := ((2 ^ 144 - nAccS l : Nat) : ℝ) / 2 ^ 144

theorem fmSR_nonneg (l : Nat) : 0 ≤ fmSR l := by unfold fmSR; positivity

theorem failMass_decodeHWotsTargetS_eq (l c : Nat) (hc : c < htCarryT l) :
    failMass (WotsSkip.filterOk (decodeHWotsTarget l c) (WotsSkip.skipOK l)) = ENNReal.ofReal (fmSR l) := by
  rw [failMass_decodeHWotsTargetS l c hc, fmSR, ENNReal.ofReal_div_of_pos (by positivity)]
  simp

/-- **Row numerics (2828 row; `SR` and `htMaxCtr` of lit2828 use `N_SKIP`)**: the success potential. -/
theorem htSf_stepS {l : Nat} (hl : l < D_LAYERS) :
    zSign * ((1 - ENNReal.ofReal (fmSR l)) + ENNReal.ofReal (fmSR l) * htSf l) ≤ htSf l := by
  have hle := nAccS_le l
  have h1 : 1 - ENNReal.ofReal (fmSR l) = ENNReal.ofReal ((nAccS l : ℝ) / 2 ^ 144) := by
    symm
    refine ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ?_
    rw [← ENNReal.ofReal_add (by positivity) (fmSR_nonneg l)]
    have hsum : (nAccS l : ℝ) / 2 ^ 144 + fmSR l = 1 := by
      unfold fmSR
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [hsum, ENNReal.ofReal_one]
  rw [h1, htSf]
  refine (mul_le_mul' zSign_le_zr le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (fmSR_nonneg l), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (fmSR_nonneg l) (Sr_nonneg l)),
    ← ENNReal.ofReal_mul zrR_nonneg]
  apply ENNReal.ofReal_le_ofReal
  set sn : Nat := if l = 2 then SR2_NUM else SR0_NUM
  set sd : Nat := if l = 2 then SR2_DEN else SR0_DEN
  have hSr : Sr l = (sn : ℝ) / (sd : ℝ) := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> simp [Sr, sn, sd]
  have hsdPos : (0 : ℝ) < (sd : ℝ) := by
    dsimp [sd]; split_ifs <;> positivity
  have hnat : ZR_NUM * (nAccS l * sd + (2 ^ 144 - nAccS l) * sn) ≤ ZR_DEN * 2 ^ 144 * sn := by
    dsimp [sn, sd]
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide +kernel
  have hR : ((ZR_NUM * (nAccS l * sd + (2 ^ 144 - nAccS l) * sn) : Nat) : ℝ) ≤
      ((ZR_DEN * 2 ^ 144 * sn : Nat) : ℝ) := by
    exact_mod_cast hnat
  rw [hSr]
  unfold zrR fmSR
  have hDpos : (0 : ℝ) < (ZR_DEN : ℝ) * 2 ^ 144 * (sd : ℝ) := by unfold ZR_DEN; positivity
  rw [← mul_le_mul_iff_left₀ hDpos]
  have hlhs : ((ZR_NUM : ℝ) / ZR_DEN * ((nAccS l : ℝ) / 2 ^ 144 +
      ((2 ^ 144 - nAccS l : Nat) : ℝ) / 2 ^ 144 * ((sn : ℝ) / sd))) * ((ZR_DEN : ℝ) * 2 ^ 144 * sd) =
      ((ZR_NUM * (nAccS l * sd + (2 ^ 144 - nAccS l) * sn) : Nat) : ℝ) := by
    have h1' : (ZR_DEN : ℝ) ≠ 0 := by unfold ZR_DEN; positivity
    have h2' : (sd : ℝ) ≠ 0 := hsdPos.ne'
    push_cast; field_simp
  have hrhs : ((sn : ℝ) / sd) * ((ZR_DEN : ℝ) * 2 ^ 144 * sd) =
      ((ZR_DEN * 2 ^ 144 * sn : Nat) : ℝ) := by
    have h2' : (sd : ℝ) ≠ 0 := hsdPos.ne'
    push_cast; field_simp; ring
  rw [hlhs, hrhs]
  exact hR

/-- **Row numerics (2828 row)**: the counter range certifies `fmS^R ≤ 2^-B`. -/
theorem fmSR_pow_le {l : Nat} (hl : l < D_LAYERS) : fmSR l ^ htMaxCtr l ≤ ((1 : ℝ) / 2) ^ htPrBits l := by
  have hle := nAccS_le l
  have hA : (0 : ℝ) < 2 ^ 144 := by positivity
  have hcast : ((2 ^ 144 - nAccS l : Nat) : ℝ) = (2 : ℝ) ^ 144 - (nAccS l : ℝ) := by
    rw [Nat.cast_sub hle]; push_cast; ring
  unfold fmSR
  rw [hcast]
  apply pow_one_sub_le_inv_two_pow_quad (by positivity) (by exact_mod_cast hle) hA
  have hnat : 2 * htPrBits l * 6931471808 * (2 ^ 144) ^ 2 ≤
      (2 * nAccS l * 2 ^ 144 + nAccS l ^ 2) * htMaxCtr l * 10000000000 := by
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide +kernel
  have hR : ((2 * htPrBits l * 6931471808 * (2 ^ 144) ^ 2 : Nat) : ℝ) ≤
      (((2 * nAccS l * 2 ^ 144 + nAccS l ^ 2) * htMaxCtr l * 10000000000 : Nat) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hR
  linarith

/-- Per-layer rational bound `q_l` on the skipped-hit ratio `(N_HTX - N_SKIP) / N_HTX`. -/
def qNumB : Nat → Nat
  | 2 => 259
  | _ => 1555

def qDenB : Nat → Nat
  | _ => 10000000

theorem qDenB_pos (l : Nat) : 0 < qDenB l := by rcases l with _ | _ | _ | k <;> simp [qDenB]

/-- `q_l^(SKIP_K + 1)` as a real. -/
noncomputable def qR7 (l : Nat) : ℝ := ((qNumB l : ℝ) / qDenB l) ^ (SKIP_K + 1)

theorem qR7_nonneg (l : Nat) : 0 ≤ qR7 l := by unfold qR7; positivity

/-- Row-generic (`decide +kernel` evaluates `N_SKIP` on either row). -/
theorem skipRatio_leB (l : Nat) (hl : l < D_LAYERS) :
    (N_HTX l - WotsSkip.N_SKIP l) * qDenB l ≤ qNumB l * N_HTX l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Skipped hits are at most a `q_l` fraction of the hits, at any carry. -/
theorem prob_skipBad_le (l c : Nat) (hc : c < htCarryT l) (hl : l < D_LAYERS) :
    Pr[fun u => ¬ decodeHWotsTarget l c u = none ∧
        ¬ (∃ v, decodeHWotsTarget l c u = some v ∧ WotsSkip.skipOK l v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      ((qNumB l : ℝ≥0∞) / qDenB l) *
        Pr[fun u => ¬ decodeHWotsTarget l c u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  classical
  have hbad_iff : ∀ u, (¬ decodeHWotsTarget l c u = none ∧
        ¬ (∃ v, decodeHWotsTarget l c u = some v ∧ WotsSkip.skipOK l v = true)) ↔
      ((decodeHWotsTarget l c u).isSome = true ∧
        ¬ (WotsSkip.filterOk (decodeHWotsTarget l c) (WotsSkip.skipOK l) u).isSome = true) := by
    intro u
    unfold WotsSkip.filterOk
    cases hd : decodeHWotsTarget l c u with
    | none => simp
    | some v => cases hok : WotsSkip.skipOK l v <;> simp [hok]
  have hhit_iff : ∀ u, (¬ decodeHWotsTarget l c u = none) ↔ (decodeHWotsTarget l c u).isSome = true := by
    intro u; cases decodeHWotsTarget l c u <;> simp
  have hcH : (Finset.univ.filter fun u : BitVec 256 => (decodeHWotsTarget l c u).isSome = true).card =
      K_HIT_144 * N_HTX l * 2 ^ 112 := card_decodeHWotsTarget_some l c hc
  have hcG : (Finset.univ.filter fun u : BitVec 256 =>
      (WotsSkip.filterOk (decodeHWotsTarget l c) (WotsSkip.skipOK l) u).isSome = true).card =
      K_HIT_144 * WotsSkip.N_SKIP l * 2 ^ 112 := WotsSkip.card_decodeHWotsTargetS_some l c hc
  have hsub : (Finset.univ.filter fun u : BitVec 256 =>
      (WotsSkip.filterOk (decodeHWotsTarget l c) (WotsSkip.skipOK l) u).isSome = true) ⊆
      (Finset.univ.filter fun u : BitVec 256 => (decodeHWotsTarget l c u).isSome = true) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact WotsSkip.decodeHWotsTargetS_isSome_le hu
  have hcB : (Finset.univ.filter fun u : BitVec 256 => ¬ decodeHWotsTarget l c u = none ∧
        ¬ (∃ v, decodeHWotsTarget l c u = some v ∧ WotsSkip.skipOK l v = true)).card =
      K_HIT_144 * N_HTX l * 2 ^ 112 - K_HIT_144 * WotsSkip.N_SKIP l * 2 ^ 112 := by
    rw [← hcH, ← hcG, ← Finset.card_sdiff_of_subset hsub]
    refine congrArg Finset.card ?_
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, hbad_iff]
  have hcH' : (Finset.univ.filter fun u : BitVec 256 => ¬ decodeHWotsTarget l c u = none).card =
      K_HIT_144 * N_HTX l * 2 ^ 112 := by
    rw [← hcH]; refine congrArg Finset.card ?_; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhit_iff]
  have hN := skipRatio_leB l hl
  have hnat : (K_HIT_144 * N_HTX l * 2 ^ 112 - K_HIT_144 * WotsSkip.N_SKIP l * 2 ^ 112) * qDenB l ≤
      qNumB l * (K_HIT_144 * N_HTX l * 2 ^ 112) := by
    have e : K_HIT_144 * N_HTX l * 2 ^ 112 - K_HIT_144 * WotsSkip.N_SKIP l * 2 ^ 112 =
        (N_HTX l - WotsSkip.N_SKIP l) * (K_HIT_144 * 2 ^ 112) := by
      rw [Nat.sub_mul]; ring_nf
    rw [e]
    calc (N_HTX l - WotsSkip.N_SKIP l) * (K_HIT_144 * 2 ^ 112) * qDenB l
        = ((N_HTX l - WotsSkip.N_SKIP l) * qDenB l) * (K_HIT_144 * 2 ^ 112) := by ring
      _ ≤ (qNumB l * N_HTX l) * (K_HIT_144 * 2 ^ 112) := Nat.mul_le_mul_right _ hN
      _ = qNumB l * (K_HIT_144 * N_HTX l * 2 ^ 112) := by ring
  rw [probEvent_uniformSample, probEvent_uniformSample, hcB, hcH']
  set cB : Nat := K_HIT_144 * N_HTX l * 2 ^ 112 - K_HIT_144 * WotsSkip.N_SKIP l * 2 ^ 112
  set cH : Nat := K_HIT_144 * N_HTX l * 2 ^ 112
  set T : ℝ≥0∞ := (Fintype.card (BitVec 256) : ℝ≥0∞)
  have hden : (qDenB l : ℝ≥0∞) ≠ 0 := by exact_mod_cast (qDenB_pos l).ne'
  have hden' : (qDenB l : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hkey : (cB : ℝ≥0∞) ≤ ((qNumB l : ℝ≥0∞) / qDenB l) * (cH : ℝ≥0∞) := by
    have e : ((qNumB l : ℝ≥0∞) / qDenB l) * (cH : ℝ≥0∞) = ((qNumB l : ℝ≥0∞) * cH) / qDenB l := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    rw [e, ENNReal.le_div_iff_mul_le (Or.inl hden) (Or.inl hden')]
    exact_mod_cast hnat
  calc (cB : ℝ≥0∞) / T ≤ (((qNumB l : ℝ≥0∞) / qDenB l) * (cH : ℝ≥0∞)) / T := ENNReal.div_le_div_right hkey _
    _ = ((qNumB l : ℝ≥0∞) / qDenB l) * ((cH : ℝ≥0∞) / T) := by rw [mul_div_assoc]

/-- Failure coefficient of one layer under B: exhaustion plus the skip cap. -/
theorem Fl_leS {l : Nat} (hl : l < D_LAYERS) :
    zSign ^ htSibCost l * ((zSign * ENNReal.ofReal (fmSR l)) ^ htMaxCtr l +
        zSign ^ htMaxCtr l * ((qNumB l : ℝ≥0∞) / qDenB l) ^ (SKIP_K + 1)) ≤
      ENNReal.ofReal (zSibR l * zRr l * ((1 / 2) ^ htPrBits l + qR7 l)) := by
  have hq : ((qNumB l : ℝ≥0∞) / qDenB l) ^ (SKIP_K + 1) = ENNReal.ofReal (qR7 l) := by
    rw [qR7, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast qDenB_pos l),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hq, mul_pow, ← ENNReal.ofReal_pow (fmSR_nonneg l), mul_add,
    ENNReal.ofReal_mul (mul_nonneg (zSibR_nonneg l) (zRr_nonneg l)),
    ENNReal.ofReal_add (by positivity) (qR7_nonneg l), ENNReal.ofReal_mul (zSibR_nonneg l), mul_add]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul' (mul_le_mul' (zSib_le hl) (zR_le hl)) (ENNReal.ofReal_le_ofReal (fmSR_pow_le hl))
  · rw [← mul_assoc]
    exact mul_le_mul' (mul_le_mul' (zSib_le hl) (zR_le hl)) le_rfl

/-! ### 2. Affine Attempt Bounds (`HB0`, `HB2`) & 21-Entry Contracting Potential `Ujt` -/

noncomputable def a0R : ℝ := (2528895629 : ℝ) / 1000000
noncomputable def b0R : ℝ := (3113993 : ℝ) / 4000000000
noncomputable def a2R : ℝ := 30715
noncomputable def b2R : ℝ := 274

noncomputable def fmMsgR : ℝ := ((HMSG_DEN_174 - HMSG_PASS_174 : Nat) : ℝ) / (HMSG_DEN_174 : ℝ)
noncomputable def pAccR : ℝ := (HMSG_PASS_174 : ℝ) / (HMSG_DEN_174 : ℝ)

theorem a0R_nonneg : 0 ≤ a0R := by unfold a0R; positivity
theorem b0R_nonneg : 0 ≤ b0R := by unfold b0R; positivity
theorem a2R_nonneg : 0 ≤ a2R := by unfold a2R; positivity
theorem b2R_nonneg : 0 ≤ b2R := by unfold b2R; positivity
theorem fmMsgR_nonneg : 0 ≤ fmMsgR := by unfold fmMsgR; positivity
theorem pAccR_nonneg : 0 ≤ pAccR := by unfold pAccR; positivity

/-- Exact 4-layer affine recurrence `hbRec L0 l (next, X)` with failure continuation `X`. -/
noncomputable def hbRec (L0 l : Nat) (next X : ℝ) : ℝ :=
  if L0 ≤ l then Sr l * zTr l * next + zSibR l * zRr l * ((1 / 2) ^ htPrBits l + qR7 l) * X
  else zRr l * (zTr l * next + zSibR l * X)

noncomputable def hb4 (L0 : Nat) (X : ℝ) : ℝ :=
  hbRec L0 0 (hbRec L0 1 (hbRec L0 2 (hbRec L0 3 1 X) X) X) X

theorem hb4_0_le {X : ℝ} (hX : 0 ≤ X) : hb4 0 X ≤ a0R + b0R * X := by
  have hlin : hb4 0 X =
      (Sr 0 * zTr 0 * (Sr 1 * zTr 1 * (Sr 2 * zTr 2 * (Sr 3 * zTr 3)))) +
      (Sr 0 * zTr 0 * (Sr 1 * zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * ((1 / 2) ^ htPrBits 3 + qR7 3)) +
        zSibR 2 * zRr 2 * ((1 / 2) ^ htPrBits 2 + qR7 2)) + zSibR 1 * zRr 1 * ((1 / 2) ^ htPrBits 1 + qR7 1)) +
        zSibR 0 * zRr 0 * ((1 / 2) ^ htPrBits 0 + qR7 0)) * X := by
    unfold hb4 hbRec
    simp only [Nat.zero_le, ↓reduceIte]
    ring
  rw [hlin]
  have ha : Sr 0 * zTr 0 * (Sr 1 * zTr 1 * (Sr 2 * zTr 2 * (Sr 3 * zTr 3))) ≤ a0R := by
    unfold a0R Sr zTr SR0_NUM SR0_DEN SR2_NUM SR2_DEN
      zTr0_SN zTr0_SD zTr0_IP zTr1_SN zTr1_SD zTr1_IP zTr2_SN zTr2_SD zTr2_IP zTr3_SN zTr3_SD zTr3_IP
    norm_num
  have hb3 : zSibR 3 * zRr 3 * ((1 / 2) ^ htPrBits 3 + qR7 3) ≤ (1 : ℝ) / 10 ^ 10 := by
    unfold zSibR zRr htPrBits qR7 qNumB qDenB zRr3_SN zRr3_SD zRr3_IP; norm_num [SKIP_K]
  have hb : Sr 0 * zTr 0 * (Sr 1 * zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * ((1 / 2) ^ htPrBits 3 + qR7 3)) +
      zSibR 2 * zRr 2 * ((1 / 2) ^ htPrBits 2 + qR7 2)) + zSibR 1 * zRr 1 * ((1 / 2) ^ htPrBits 1 + qR7 1)) +
      zSibR 0 * zRr 0 * ((1 / 2) ^ htPrBits 0 + qR7 0) ≤ b0R := by
    have hstep : Sr 0 * zTr 0 * (Sr 1 * zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * ((1 / 2) ^ htPrBits 3 + qR7 3)) +
        zSibR 2 * zRr 2 * ((1 / 2) ^ htPrBits 2 + qR7 2)) + zSibR 1 * zRr 1 * ((1 / 2) ^ htPrBits 1 + qR7 1)) +
        zSibR 0 * zRr 0 * ((1 / 2) ^ htPrBits 0 + qR7 0) ≤
        Sr 0 * zTr 0 * (Sr 1 * zTr 1 * (Sr 2 * zTr 2 * ((1 : ℝ) / 10 ^ 10) +
        zSibR 2 * zRr 2 * ((1 / 2) ^ htPrBits 2 + qR7 2)) + zSibR 1 * zRr 1 * ((1 / 2) ^ htPrBits 1 + qR7 1)) +
        zSibR 0 * zRr 0 * ((1 / 2) ^ htPrBits 0 + qR7 0) := by
      have := Sr_nonneg 0; have := zTr_nonneg 0; have := Sr_nonneg 1; have := zTr_nonneg 1
      have := Sr_nonneg 2; have := zTr_nonneg 2
      gcongr
    refine hstep.trans ?_
    unfold b0R Sr zTr zSibR zRr htPrBits SR0_NUM SR0_DEN SR2_NUM SR2_DEN
      zTr0_SN zTr0_SD zTr0_IP zTr1_SN zTr1_SD zTr1_IP zTr2_SN zTr2_SD zTr2_IP
      zRr0_SN zRr0_SD zRr0_IP zRr1_SN zRr1_SD zRr1_IP zRr2_SN zRr2_SD zRr2_IP qR7 qNumB qDenB
    norm_num [SKIP_K]
  exact add_le_add ha (mul_le_mul_of_nonneg_right hb hX)

theorem hb4_2_le {X : ℝ} (hX : 0 ≤ X) : hb4 2 X ≤ a2R + b2R * X := by
  have hlin : hb4 2 X =
      (zRr 0 * zTr 0 * (zRr 1 * zTr 1 * (Sr 2 * zTr 2 * (Sr 3 * zTr 3)))) +
      (zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * ((1 / 2) ^ htPrBits 3 + qR7 3)) +
        zSibR 2 * zRr 2 * ((1 / 2) ^ htPrBits 2 + qR7 2)) + zSibR 1)) + zSibR 0)) * X := by
    unfold hb4 hbRec
    simp only [show ¬ ((2 : Nat) ≤ 0) by decide, show ¬ ((2 : Nat) ≤ 1) by decide,
      show (2 : Nat) ≤ 2 by decide, show (2 : Nat) ≤ 3 by decide, ↓reduceIte]
    ring
  rw [hlin]
  have ha : zRr 0 * zTr 0 * (zRr 1 * zTr 1 * (Sr 2 * zTr 2 * (Sr 3 * zTr 3))) ≤ a2R := by
    unfold a2R Sr zTr zRr SR0_NUM SR0_DEN SR2_NUM SR2_DEN
      zTr0_SN zTr0_SD zTr0_IP zTr1_SN zTr1_SD zTr1_IP zTr2_SN zTr2_SD zTr2_IP zTr3_SN zTr3_SD zTr3_IP
      zRr0_SN zRr0_SD zRr0_IP zRr1_SN zRr1_SD zRr1_IP
    norm_num
  have hb3 : zSibR 3 * zRr 3 * ((1 / 2) ^ htPrBits 3 + qR7 3) ≤ (1 : ℝ) / 10 ^ 10 := by
    unfold zSibR zRr htPrBits qR7 qNumB qDenB zRr3_SN zRr3_SD zRr3_IP; norm_num [SKIP_K]
  have hb : zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * ((1 / 2) ^ htPrBits 3 + qR7 3)) +
      zSibR 2 * zRr 2 * ((1 / 2) ^ htPrBits 2 + qR7 2)) + zSibR 1)) + zSibR 0) ≤ b2R := by
    have hstep : zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * (zSibR 3 * zRr 3 * ((1 / 2) ^ htPrBits 3 + qR7 3)) +
        zSibR 2 * zRr 2 * ((1 / 2) ^ htPrBits 2 + qR7 2)) + zSibR 1)) + zSibR 0) ≤
        zRr 0 * (zTr 0 * (zRr 1 * (zTr 1 * (Sr 2 * zTr 2 * ((1 : ℝ) / 10 ^ 10) +
        zSibR 2 * zRr 2 * ((1 / 2) ^ htPrBits 2 + qR7 2)) + zSibR 1)) + zSibR 0) := by
      have := zRr_nonneg 0; have := zTr_nonneg 0; have := zRr_nonneg 1; have := zTr_nonneg 1
      have := Sr_nonneg 2; have := zTr_nonneg 2
      gcongr
    refine hstep.trans ?_
    unfold b2R Sr zTr zSibR zRr htPrBits SR2_NUM SR2_DEN
      zTr0_SN zTr0_SD zTr0_IP zTr1_SN zTr1_SD zTr1_IP zTr2_SN zTr2_SD zTr2_IP
      zRr0_SN zRr0_SD zRr0_IP zRr1_SN zRr1_SD zRr1_IP zRr2_SN zRr2_SD zRr2_IP qR7 qNumB qDenB
    norm_num [SKIP_K]
  exact add_le_add ha (mul_le_mul_of_nonneg_right hb hX)

/-- Contracting integer potential `Ujt j` (`j = 0..20`), capped at `REJ_CAP = 19` (`Ujt 20 = 1`). -/
def Ujt : Nat → Nat
  | 0 => 20664
  | 1 => 20738
  | 2 => 20814
  | 3 => 20890
  | 4 => 20966
  | 5 => 21043
  | 6 => 21121
  | 7 => 21199
  | 8 => 21278
  | 9 => 21357
  | 10 => 21437
  | 11 => 21517
  | 12 => 21599
  | 13 => 21680
  | 14 => 21763
  | 15 => 21846
  | 16 => 21929
  | 17 => 22013
  | 18 => 22098
  | 19 => 22184
  | 20 => 22270
  | 21 => 22357
  | 22 => 22445
  | 23 => 22533
  | 24 => 22622
  | 25 => 22712
  | 26 => 22802
  | 27 => 22893
  | 28 => 22984
  | 29 => 22907
  | _ => 1

theorem one_le_Ujt (j : Nat) : 1 ≤ Ujt j := by
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp [Ujt]

/-- Exact cross-multiplied `Nat` check for all `j < 20`:
    `zrR · (fmMsgR · U_j + pAccR · (j/416 · U_j + zFr · (a0R + b0R · U_{j+1}) + j/(416·512·1024) · zFr · (a2R + b2R · U_{j+1}))) ≤ U_j`. -/
def levelCheckNat (j : Nat) : Bool :=
  let uj := Ujt j
  let ujn := Ujt (j + 1)
  -- Common denominator: D = ZR_DEN * HMSG_DEN_174 * (416 * 512 * 1024) * zFr_SD * 4000000000
  -- Scale zFr = (zFr_SN * 4) / zFr_SD, a0R = (2359635813 * 4000) / 4000000000, b0R = 112242 / 4000000000
  let M_L1 := 416 * 512 * 1024
  let ZFN := zFr_SN * 4
  let ZFD := zFr_SD
  let B0D := 4000000000
  let hb0N := 2528895629 * 4000 + 3113993 * ujn
  let hb2N := (30715 + 274 * ujn) * B0D
  let lhs := ZR_NUM * (
    (HMSG_DEN_174 - HMSG_PASS_174) * uj * M_L1 * ZFD * B0D +
    HMSG_PASS_174 * (
      j * (512 * 1024) * uj * ZFD * B0D +
      M_L1 * ZFN * hb0N +
      j * ZFN * hb2N))
  let rhs := ZR_DEN * HMSG_DEN_174 * M_L1 * ZFD * B0D * uj
  decide (lhs ≤ rhs)

theorem levelCheckNat_all : ((List.range 30).all levelCheckNat) = true := by decide +kernel

theorem levelOK_real {j : Nat} (hj : j < 30) :
    zrR * (fmMsgR * (Ujt j : ℝ) + pAccR * (
      ((j : ℝ) / 416) * (Ujt j : ℝ) +
      zFr * (a0R + b0R * (Ujt (j + 1) : ℝ)) +
      ((j : ℝ) / (416 * 512 * 1024)) * (zFr * (a2R + b2R * (Ujt (j + 1) : ℝ))))) ≤ (Ujt j : ℝ) := by
  have hchk : levelCheckNat j = true :=
    List.all_eq_true.mp levelCheckNat_all j (List.mem_range.mpr hj)
  unfold levelCheckNat at hchk
  have hnat := of_decide_eq_true hchk
  have hR : ((ZR_NUM * (
      (HMSG_DEN_174 - HMSG_PASS_174) * Ujt j * (416 * 512 * 1024) * zFr_SD * 4000000000 +
      HMSG_PASS_174 * (
        j * (512 * 1024) * Ujt j * zFr_SD * 4000000000 +
        (416 * 512 * 1024) * (zFr_SN * 4) * (2528895629 * 4000 + 3113993 * Ujt (j + 1)) +
        j * (zFr_SN * 4) * ((30715 + 274 * Ujt (j + 1)) * 4000000000))) : Nat) : ℝ) ≤
      ((ZR_DEN * HMSG_DEN_174 * (416 * 512 * 1024) * zFr_SD * 4000000000 * Ujt j : Nat) : ℝ) := by
    exact_mod_cast hnat
  set D : ℝ := (ZR_DEN : ℝ) * (HMSG_DEN_174 : ℝ) * (416 * 512 * 1024 : ℝ) * (zFr_SD : ℝ) * (4000000000 : ℝ)
  have hDpos : 0 < D := by unfold D ZR_DEN HMSG_DEN_174 zFr_SD; positivity
  rw [← mul_le_mul_iff_left₀ hDpos]
  have hident :
      zrR * (fmMsgR * (Ujt j : ℝ) + pAccR * (
        ((j : ℝ) / 416) * (Ujt j : ℝ) +
        zFr * (a0R + b0R * (Ujt (j + 1) : ℝ)) +
        ((j : ℝ) / (416 * 512 * 1024)) * (zFr * (a2R + b2R * (Ujt (j + 1) : ℝ))))) * D =
      ((ZR_NUM * (
        (HMSG_DEN_174 - HMSG_PASS_174) * Ujt j * (416 * 512 * 1024) * zFr_SD * 4000000000 +
        HMSG_PASS_174 * (
          j * (512 * 1024) * Ujt j * zFr_SD * 4000000000 +
          (416 * 512 * 1024) * (zFr_SN * 4) * (2528895629 * 4000 + 3113993 * Ujt (j + 1)) +
          j * (zFr_SN * 4) * ((30715 + 274 * Ujt (j + 1)) * 4000000000))) : Nat) : ℝ) := by
    unfold D zrR fmMsgR pAccR zFr a0R b0R a2R b2R zFr_IP
    have h1 : (ZR_DEN : ℝ) ≠ 0 := by unfold ZR_DEN; positivity
    have h2 : (HMSG_DEN_174 : ℝ) ≠ 0 := by unfold HMSG_DEN_174; positivity
    have h3 : (zFr_SD : ℝ) ≠ 0 := by unfold zFr_SD; positivity
    push_cast; field_simp; ring
  have hrhs : (Ujt j : ℝ) * D =
      ((ZR_DEN * HMSG_DEN_174 * (416 * 512 * 1024) * zFr_SD * 4000000000 * Ujt j : Nat) : ℝ) := by
    unfold D; push_cast; ring
  rw [hident, hrhs]
  exact hR

theorem zL3_U0_le : zL3r * (Ujt 0 : ℝ) ≤ (2 : ℝ) ^ 16 := by
  unfold zL3r zrR Ujt zL3Pre_SN zL3Pre_SD zL3Pre_IP ZR_NUM ZR_DEN
  norm_num

/-- Three-way split of an expectation under the uniform draw. -/
theorem ev_split3_le (N G : BitVec 256 → Prop) [DecidablePred N] [DecidablePred G] (x y w : ENNReal)
    (g : BitVec 256 → ENNReal) (hg : ∀ u, g u ≤ if N u then x else if G u then y else w) :
    expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g ≤
      Pr[N | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * x +
        Pr[fun u => ¬ N u ∧ G u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * y +
          Pr[fun u => ¬ N u ∧ ¬ G u | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] * w := by
  calc expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) g
      ≤ expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256))
          (fun u => ((if N u then 1 else 0) * x + (if ¬ N u ∧ G u then 1 else 0) * y) +
            (if ¬ N u ∧ ¬ G u then 1 else 0) * w) :=
        expectedValue_mono _ fun u => (hg u).trans (by by_cases hN : N u <;> by_cases hG : G u <;> simp [hN, hG])
    _ = _ := by
        rw [expectedValue_add, expectedValue_add, expectedValue_mul_const, expectedValue_mul_const,
          expectedValue_mul_const, expectedValue_ite_one, expectedValue_ite_one, expectedValue_ite_one]

/-- Value after a skipped hit with remaining budget `k`: fail (`Xf`) at `k = 0`, else `next (k - 1)`. -/
def capY (next : Nat → ENNReal) (Xf : ENNReal) : Nat → ENNReal
  | 0 => Xf
  | k' + 1 => next k'

/-- Fresh capped counter search (PIS-2 skip rule B, budget `k`) followed by continuation `g`. -/
theorem V_searchLoopSkip_cont {β γ : Type} (z S q : ENNReal) (hz : 1 ≤ z) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (ok : β → Bool)
    (bound : Nat) (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s')
    (g : Option (Nat × β) → OracleComp HashSpec γ) (Xs Xf : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → ok v = true → V z (g (some (ctr, v))) c ≤ Xs)
    (hgf : ∀ c, R c → V z (g none) c ≤ Xf)
    (hS : z * ((1 - failMass (WotsSkip.filterOk decode ok)) + failMass (WotsSkip.filterOk decode ok) * S) ≤ S)
    (hq : Pr[fun u => ¬ decode u = none ∧ ¬ (∃ v, decode u = some v ∧ ok v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      q * Pr[fun u => ¬ decode u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))]) :
    ∀ fuel ctr0 k, ctr0 + fuel ≤ bound → ∀ c, R c → (∀ s, ctr0 ≤ s → s < bound → c (inputs s) = none) →
      V z (WotsSkip.searchLoopSkip inputs decode ok fuel ctr0 k >>= g) c ≤
        S * Xs + ((z * failMass (WotsSkip.filterOk decode ok)) ^ fuel + z ^ fuel * q ^ (k + 1)) * Xf := by
  classical
  set mN := Pr[fun u => decode u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] with hmN
  set mG := Pr[fun u => ¬ decode u = none ∧ (∃ v, decode u = some v ∧ ok v = true) |
    ($ᵗ BitVec 256 : ProbComp (BitVec 256))] with hmG
  set mB := Pr[fun u => ¬ decode u = none ∧ ¬ (∃ v, decode u = some v ∧ ok v = true) |
    ($ᵗ BitVec 256 : ProbComp (BitVec 256))] with hmB
  set fmS := failMass (WotsSkip.filterOk decode ok) with hfmS
  -- masses
  have hNot : Pr[fun u => ¬ decode u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = mG + mB := by
    rw [hmG, hmB, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    by_cases h1 : decode u = none <;> by_cases h2 : (∃ v, decode u = some v ∧ ok v = true) <;> simp [h1, h2]
  have hNH : mN + (mG + mB) = 1 := by
    rw [← hNot, hmN]
    have h := probEvent_not_uniform (fun u => decode u = none)
    rw [h]; exact add_tsub_cancel_of_le probEvent_le_one
  have hfm : fmS = mN + mB := by
    rw [hfmS, failMass_eq_probEvent, hmN, hmB, probEvent_eq_tsum_ite, probEvent_eq_tsum_ite,
      probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    unfold WotsSkip.filterOk
    cases hd : decode u with
    | none => simp
    | some v => cases hok : ok v <;> simp [hok]
  have hG1 : 1 - fmS = mG := by
    rw [hfm, ← hNH]
    rw [show mN + (mG + mB) = (mN + mB) + mG by ring]
    exact ENNReal.add_sub_cancel_left (by
      have : mN + mB ≤ 1 := by rw [← hNH]; exact add_le_add le_rfl le_add_self
      exact ne_top_of_le_ne_top ENNReal.one_ne_top this)
  have hqN : mN * q + mB ≤ q :=
    calc mN * q + mB ≤ mN * q + q * (mG + mB) := add_le_add le_rfl (hNot ▸ hq)
      _ = q * (mN + (mG + mB)) := by ring
      _ = q := by rw [hNH, mul_one]
  have hS' : z * (mG + (mN + mB) * S) ≤ S := by rw [← hG1, ← hfm]; exact hS
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0 k _ c hRc _
    simp only [WotsSkip.searchLoopSkip, pure_bind, pow_zero, one_mul]
    calc V z (g none) c ≤ Xf := hgf c hRc
      _ ≤ (1 + q ^ (k + 1)) * Xf := le_mul_of_one_le_left bot_le le_self_add
      _ ≤ S * Xs + (1 + q ^ (k + 1)) * Xf := le_add_self
  | succ fuel ih =>
    intro ctr0 k hb c hRc hfresh
    rw [searchLoopSkip_succ, bind_assoc, V_query, hblk ctr0 (by omega),
      expectedValue_ro_fresh _ _ (hfresh ctr0 le_rfl (by omega))]
    have hfresh' : ∀ u, ∀ s, ctr0 + 1 ≤ s → s < bound → (c.cacheQuery (inputs ctr0) u) (inputs s) = none := by
      intro u s hs hsb
      rw [QueryCache.cacheQuery_of_ne]
      · exact hfresh s (by omega) hsb
      · intro heq; have := hinj s ctr0 hsb (by omega) heq; omega
    have hstep := ev_split3_le (fun u => decode u = none) (fun u => ∃ v, decode u = some v ∧ ok v = true)
      (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k + 1)) * Xf) Xs
      (capY (fun k' => S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1)) * Xf) Xf k)
      (fun u => V z ((match decode u with
          | none => WotsSkip.searchLoopSkip inputs decode ok fuel (ctr0 + 1) k
          | some v =>
              if ok v = true then pure (some (ctr0, v))
              else match k with
                | 0 => pure none
                | k' + 1 => WotsSkip.searchLoopSkip inputs decode ok fuel (ctr0 + 1) k') >>= g)
          (c.cacheQuery (inputs ctr0) u))
      (fun u => by
        have hRu := hR c ctr0 u (by omega) hRc
        cases hd : decode u with
        | none =>
          simp only [if_true]
          exact ih (ctr0 + 1) k (by omega) _ hRu (hfresh' u)
        | some v =>
          simp only [reduceCtorEq, if_false]
          cases hok : ok v with
          | true =>
            have hG : ∃ v', some v = some v' ∧ ok v' = true := ⟨v, rfl, hok⟩
            simp only [if_true, pure_bind, hG]
            exact hgs _ ctr0 v u hRu hd hok
          | false =>
            have hG : ¬ ∃ v', some v = some v' ∧ ok v' = true := by
              rintro ⟨v', hv', h'⟩; cases hv'; rw [hok] at h'; cases h'
            simp only [Bool.false_eq_true, if_false, hG]
            cases k with
            | zero => simp only [pure_bind, capY]; exact hgf _ hRu
            | succ k' => simp only [capY]; exact ih (ctr0 + 1) k' (by omega) _ hRu (hfresh' u))
    -- `hstep : E ≤ mN * X1 + mG * Xs + mB * Y`
    rw [← hmN, ← hmG, ← hmB] at hstep
    calc z ^ 1 * expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _
        ≤ z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k + 1)) * Xf) + mG * Xs +
            mB * capY (fun k' => S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1)) * Xf) Xf k) := by
          rw [pow_one]; exact mul_le_mul' le_rfl hstep
      _ ≤ S * Xs + ((z * fmS) ^ (fuel + 1) + z ^ (fuel + 1) * q ^ (k + 1)) * Xf := by
          cases k with
          | zero =>
            change z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (0 + 1)) * Xf) + mG * Xs + mB * Xf) ≤ _
            -- Xs part ≤ S * Xs; Xf part ≤ ...
            have hz1 : (1 : ENNReal) ≤ z ^ fuel := one_le_pow₀ hz
            calc z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (0 + 1)) * Xf) + mG * Xs + mB * Xf)
                = (z * (mG + mN * S)) * Xs + (z * mN * (z * fmS) ^ fuel + z * z ^ fuel * (mN * q) + z * mB) * Xf := by ring
              _ ≤ S * Xs + ((z * fmS) ^ (fuel + 1) + z ^ (fuel + 1) * q ^ (0 + 1)) * Xf := by
                refine add_le_add ?_ (mul_le_mul' ?_ le_rfl)
                · refine mul_le_mul' (le_trans ?_ hS') le_rfl
                  exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_self_add le_rfl))
                · have h1 : z * mN * (z * fmS) ^ fuel ≤ (z * fmS) ^ (fuel + 1) := by
                    rw [pow_succ, hfm]
                    calc z * mN * (z * (mN + mB)) ^ fuel ≤ z * (mN + mB) * (z * (mN + mB)) ^ fuel :=
                          mul_le_mul' (mul_le_mul' le_rfl le_self_add) le_rfl
                      _ = (z * (mN + mB)) ^ fuel * (z * (mN + mB)) := by ring
                  have h2 : z * z ^ fuel * (mN * q) + z * mB ≤ z ^ (fuel + 1) * q ^ (0 + 1) := by
                    calc z * z ^ fuel * (mN * q) + z * mB ≤ z * z ^ fuel * (mN * q) + z * z ^ fuel * mB :=
                          add_le_add le_rfl (mul_le_mul' (le_mul_of_one_le_right bot_le hz1) le_rfl)
                      _ = z * z ^ fuel * (mN * q + mB) := by ring
                      _ ≤ z * z ^ fuel * q := mul_le_mul' le_rfl hqN
                      _ = z ^ (fuel + 1) * q ^ (0 + 1) := by ring
                  calc z * mN * (z * fmS) ^ fuel + z * z ^ fuel * (mN * q) + z * mB
                      = z * mN * (z * fmS) ^ fuel + (z * z ^ fuel * (mN * q) + z * mB) := by ring
                    _ ≤ (z * fmS) ^ (fuel + 1) + z ^ (fuel + 1) * q ^ (0 + 1) := add_le_add h1 h2
          | succ k' =>
            change z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1 + 1)) * Xf) + mG * Xs +
              mB * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1)) * Xf)) ≤ _
            calc z * (mN * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1 + 1)) * Xf) + mG * Xs +
                  mB * (S * Xs + ((z * fmS) ^ fuel + z ^ fuel * q ^ (k' + 1)) * Xf))
                = (z * (mG + (mN + mB) * S)) * Xs +
                    (z * (mN + mB) * (z * fmS) ^ fuel + z * z ^ fuel * q ^ (k' + 1) * (mN * q + mB)) * Xf := by ring
              _ ≤ S * Xs + ((z * fmS) ^ (fuel + 1) + z ^ (fuel + 1) * q ^ (k' + 1 + 1)) * Xf := by
                refine add_le_add (mul_le_mul' hS' le_rfl) (mul_le_mul' ?_ le_rfl)
                refine add_le_add (le_of_eq ?_) ?_
                · rw [hfm]; ring
                · calc z * z ^ fuel * q ^ (k' + 1) * (mN * q + mB) ≤ z * z ^ fuel * q ^ (k' + 1) * q :=
                        mul_le_mul' le_rfl hqN
                    _ = z ^ (fuel + 1) * q ^ (k' + 1 + 1) := by ring

/-- Possibly cached capped counter search followed by continuation `g`. -/
theorem V_searchLoopSkip_crude {β γ : Type} (z : ENNReal) (hz : 1 ≤ z) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (ok : β → Bool) (bound : Nat)
    (hblk : ∀ c, c < bound → (inputs c).blocks = 1)
    (g : Option (Nat × β) → OracleComp HashSpec γ) (X : ENNReal) (R : RCache → Prop)
    (hR : ∀ c s u, s < bound → R c → R (c.cacheQuery (inputs s) u))
    (hgs : ∀ c ctr v u, R c → decode u = some v → ok v = true → V z (g (some (ctr, v))) c ≤ X)
    (hgf : ∀ c, R c → V z (g none) c ≤ X) :
    ∀ fuel ctr0 k, ctr0 + fuel ≤ bound → ∀ c, R c →
      V z (WotsSkip.searchLoopSkip inputs decode ok fuel ctr0 k >>= g) c ≤ z ^ fuel * X := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr0 k _ c hRc
    simp only [WotsSkip.searchLoopSkip, pure_bind, pow_zero, one_mul]
    exact hgf c hRc
  | succ fuel ih =>
    intro ctr0 k hb c hRc
    rw [searchLoopSkip_succ, bind_assoc, V_query, hblk ctr0 (by omega)]
    have hbnd : ∀ y ∈ support ((HashSpec.randomOracle (inputs ctr0)).run c),
        V z ((match decode y.1 with
          | none => WotsSkip.searchLoopSkip inputs decode ok fuel (ctr0 + 1) k
          | some v =>
              if ok v = true then pure (some (ctr0, v))
              else match k with
                | 0 => pure none
                | k' + 1 => WotsSkip.searchLoopSkip inputs decode ok fuel (ctr0 + 1) k') >>= g) y.2 ≤
          z ^ fuel * X := by
      intro y hy
      have hRy : R y.2 := by
        rcases mem_support_ro _ c y hy with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; exact hRc
        · rw [h2]; exact hR c ctr0 y.1 (by omega) hRc
      have hX1 : X ≤ z ^ fuel * X := le_mul_of_one_le_left bot_le (one_le_pow₀ hz)
      cases hd : decode y.1 with
      | none => exact ih (ctr0 + 1) k (by omega) _ hRy
      | some v =>
        dsimp only
        cases hok : ok v with
        | true => simp only [if_true, pure_bind]; exact (hgs _ ctr0 v y.1 hRy hd hok).trans hX1
        | false =>
          simp only [Bool.false_eq_true, if_false]
          cases k with
          | zero => simp only [pure_bind]; exact (hgf _ hRy).trans hX1
          | succ k' => exact ih (ctr0 + 1) k' (by omega) _ hRy
    rw [pow_one, pow_succ, mul_comm (z ^ fuel) z, mul_assoc]
    exact mul_le_mul' le_rfl (expectedValue_le_of_support hbnd)


/-! ### 3. Single-Layer & 4-Layer Attempt Moment Bounds -/

attribute [local irreducible] searchLoop htSubtreeM htLeafSkipM bgsSignFtsM signHtLayerM

/-- Cache growth during one signing attempt at `pos` up to layer `L`: only `tag < 2` or `covL l' pos` (`l' < L`). -/
def Sub (c0 : RCache) (pos L : Nat) (c : RCache) : Prop :=
  ∀ q, c0 q = none → ¬ (queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q) → c q = none

theorem Sub_refl (c0 : RCache) (pos L : Nat) : Sub c0 pos L c0 := fun _ h _ => h

theorem Sub_mono {c0 : RCache} {pos L L' : Nat} {c : RCache} (hLL : L ≤ L') (hs : Sub c0 pos L c) :
    Sub c0 pos L' c := by
  intro q h0 hn
  refine hs q h0 fun hh => hn ?_
  rcases hh with h | ⟨l', hl', hc⟩
  · exact Or.inl h
  · exact Or.inr ⟨l', by omega, hc⟩

theorem Sub_run {α : Type} {P : Query → Prop} {oa : OracleComp HashSpec α} (hoa : OnlyQueries P oa)
    {c0 : RCache} {pos L : Nat} (hP : ∀ q, P q → queryTag q < 2 ∨ ∃ l', l' < L ∧ covL l' pos q)
    {c : RCache} (hs : Sub c0 pos L c) : ∀ x ∈ support (roRun oa c), Sub c0 pos L x.2 :=
  fun x hx q h0 hn => roRun_preserves_fresh hoa (fun hq => hn (hP q hq)) c (hs q h0 hn) x hx

theorem Sub_cache {c0 : RCache} {pos L : Nat} {c : RCache} (hs : Sub c0 pos L c) {q0 : Query}
    (hq0 : queryTag q0 < 2 ∨ ∃ l', l' < L ∧ covL l' pos q0) (u : BitVec 256) :
    Sub c0 pos L (c.cacheQuery q0 u) := by
  intro q h0 hn
  rw [QueryCache.cacheQuery_of_ne]
  · exact hs q h0 hn
  · intro heq; subst heq; exact hn hq0

private theorem gd_posNat_lt_pow38 (gd : GoodDigest) : gd.posNat < 2 ^ 38 := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htN] at h0 h1 h2 h3 ⊢
  omega

private theorem gd_htLeafAt_lt' (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly < htN ly := by
  have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact gd.lf0.isLt
  · exact gd.lf1.isLt
  · exact gd.lf2.isLt
  · exact gd.lf3.isLt

private theorem gd_sib_lt_htN (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly ^^^ 1 < htN ly := by
  have hlt := gd_htLeafAt_lt' gd hly
  have hev : htN ly % 2 = 0 := by
    have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hnat : ∀ n k, n % 2 = 0 → k < n → k ^^^ 1 < n := by
    intro n k hn hk
    by_cases hpar : k % 2 = 0
    · have hx : k ^^^ 1 = k + 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]; omega
        | succ i =>
          have h1 : (1 : Nat).testBit (i + 1) = false := by simp [Nat.testBit_succ]
          have h2 : (k + 1).testBit (i + 1) = k.testBit (i + 1) := by
            rw [Nat.testBit_succ, Nat.testBit_succ, show (k + 1) / 2 = k / 2 by omega]
          rw [Nat.testBit_xor, h1, Bool.xor_false, h2]
      omega
    · have hx : k ^^^ 1 = k - 1 := by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero => simp [Nat.testBit_zero]; omega
        | succ i =>
          have h1 : (1 : Nat).testBit (i + 1) = false := by simp [Nat.testBit_succ]
          have h2 : (k - 1).testBit (i + 1) = k.testBit (i + 1) := by
            rw [Nat.testBit_succ, Nat.testBit_succ, show (k - 1) / 2 = k / 2 by omega]
          rw [Nat.testBit_xor, h1, Bool.xor_false, h2]
      omega
  exact hnat _ _ hev hlt

/-- One-layer `V` bound for `signHtLayerM` followed by a continuation `k`. -/
theorem V_signHtLayerM_cont (skSeed : BitVec 128) (l3Heap : L3Heap) (gd : GoodDigest)
    (ly : Nat) (hly : ly < D_LAYERS) (curL curR : Node) (c0 : RCache) (L0 : Nat)
    (hfr : L0 ≤ ly → ∀ q, covL ly gd.posNat q → c0 q = none)
    {γ : Type} (k : Option (Nat × Nat × Node × List Node × List Node × Node × Node) → OracleComp HashSpec γ)
    (Xs Xf : ℝ) (hXs0 : 0 ≤ Xs) (hXf0 : 0 ≤ Xf)
    (hks : ∀ res c, Sub c0 gd.posNat (ly + 1) c → V zSign (k (some res)) c ≤ ENNReal.ofReal Xs)
    (hkf : ∀ c, Sub c0 gd.posNat (ly + 1) c → V zSign (k none) c ≤ ENNReal.ofReal Xf)
    (c : RCache) (hsub : Sub c0 gd.posNat ly c) :
    V zSign (signHtLayerM skSeed l3Heap gd ly curL curR >>= k) c ≤
      ENNReal.ofReal (hbRec L0 ly Xs Xf) := by
  let tree := htTree ly gd.posNat
  let lf := gd.htLeafAt ly
  have hlfEq : lf = htLeaf ly gd.posNat := (gd.htLeaf_posNat hly).symm
  let authM : OracleComp HashSpec Node :=
    if ly = 3 then pure (l3Heap.auth0 lf)
    else do let (raw, _) ← htLeafM skSeed ly tree (lf ^^^ 1) none; pure (merkleNodeOf raw)
  let contM : Node → OracleComp HashSpec γ := fun auth0 =>
    let (a0Rem, targetT) := auth0Strip ly auth0
    WotsSkip.searchLoopSkip (fun ctr => wireHWots ly tree lf ctr curL curR) (decodeHWotsTarget ly targetT)
      (WotsSkip.skipOK ly) (htMaxCtr ly) 0 WotsSkip.SKIP_K >>=
    fun found =>
      match found with
      | none => k none
      | some (ctr, wdigs) =>
          (if ly < 3 then do
             let hh := htHeight ly
             let half := 2 ^ (hh - 1)
             let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) 0
             let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) half
             let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
             let layerChs := (if lf < half then lCh else rCh).getD []
             let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
             pure (ctr, a0Rem, s1Nd, restChs, layerAuth.drop 1, lTop, rTop)
           else do
             let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
             let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
             pure (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid lf, 0, 0)) >>= fun res => k (some res)
  have hauth0 : OnlyQueries (fun q => queryTag q < 2) authM ∧
      ∀ h : Hash, compBlocks h authM ≤ htSibCost ly := by
    dsimp only [authM]
    by_cases h3 : ly = 3
    · rw [if_pos h3, h3]
      exact ⟨onlyQueries_pure _ _, fun _ => by simp [htSibCost]⟩
    · simp only [h3, ↓reduceIte]
      refine ⟨onlyQueries_bind (onlyQueries_htLeafM _ _ _ _ _) fun _ => onlyQueries_pure _ _, fun h => ?_⟩
      rw [compBlocks_bind, compBlocks_htLeafM h skSeed ly tree (lf ^^^ 1) none (fun _ hc => by cases hc),
        compBlocks_pure, Nat.add_zero]
      have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 := by unfold D_LAYERS at hly; omega
      rcases hcases with rfl | rfl | rfl <;> decide
  -- Unfold `signHtLayerM` cleanly via bind associativity
  have hsignEq : signHtLayerM skSeed l3Heap gd ly curL curR >>= k = (authM >>= contM) := by
    unfold signHtLayerM
    dsimp only [authM, contM]
    by_cases h3 : ly = 3
    · rw [if_pos h3, if_pos h3, pure_bind, pure_bind, bind_assoc]
      congr 1; funext found
      cases found with
      | none => rw [pure_bind]
      | some p =>
        rcases p with ⟨ctr, wdigs⟩
        dsimp only
        rw [if_neg (by omega : ¬ ly < 3), if_neg (by omega : ¬ ly < 3)]
        conv_lhs => rw [bind_assoc]
        conv_rhs => rw [bind_assoc]
        apply congrArg; funext _; rw [pure_bind, pure_bind]
    · rw [if_neg h3, if_neg h3, bind_assoc, bind_assoc]
      congr 1; funext _; rw [pure_bind, pure_bind, bind_assoc]
      congr 1; funext found
      cases found with
      | none => rw [pure_bind]
      | some p =>
        rcases p with ⟨ctr, wdigs⟩
        dsimp only
        have hlt3 : ly < 3 := by unfold D_LAYERS at hly; omega
        rw [if_pos hlt3, if_pos hlt3]
        conv_lhs => rw [bind_assoc]
        conv_rhs => rw [bind_assoc]
        apply congrArg; funext _
        conv_lhs => rw [bind_assoc]
        conv_rhs => rw [bind_assoc]
        apply congrArg; funext _; rw [pure_bind, pure_bind]
  rw [hsignEq]
  -- Bound outer auth0 step via `V_bind_le`
  have hsubAfter : ∀ x ∈ support (roRun authM c), Sub c0 gd.posNat ly x.2 :=
    Sub_run hauth0.1 (fun q hq => Or.inl hq) hsub
  have hVauth : V zSign authM c ≤ zSign ^ htSibCost ly :=
    V_of_compBlocks_le zSign one_le_zSign authM (htSibCost ly) hauth0.2 c
  -- Now bound the continuation after `auth0`:
  let boundCont : ENNReal :=
    if L0 ≤ ly then
      htSf ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Xs) +
        ((zSign * ENNReal.ofReal (fmSR ly)) ^ htMaxCtr ly +
          zSign ^ htMaxCtr ly * ((qNumB ly : ℝ≥0∞) / qDenB ly) ^ (SKIP_K + 1)) * ENNReal.ofReal Xf
    else
      zSign ^ htMaxCtr ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf)
  have hcont : ∀ auth0 c1, Sub c0 gd.posNat ly c1 → V zSign (contM auth0) c1 ≤ boundCont := by
    intro auth0 c1 hsub1
    dsimp only [contM, boundCont]
    let gCont : Option (Nat × WotsDigits) → OracleComp HashSpec γ := fun found =>
      match found with
      | none => k none
      | some (ctr, wdigs) =>
          (if ly < 3 then do
             let hh := htHeight ly
             let half := 2 ^ (hh - 1)
             let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) 0
             let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) half
             let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
             let layerChs := (if lf < half then lCh else rCh).getD []
             let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
             pure (ctr, (auth0Strip ly auth0).1, s1Nd, restChs, layerAuth.drop 1, lTop, rTop)
           else do
             let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
             let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
             pure (ctr, (auth0Strip ly auth0).1, s1Nd, restChs, l3Heap.authMid lf, 0, 0)) >>= fun res => k (some res)
    have hTgtLt : (auth0Strip ly auth0).2 < htCarryT ly := by
      unfold auth0Strip; exact Nat.mod_lt _ (htCarryT_pos ly)
    have hfmS : failMass (WotsSkip.filterOk (decodeHWotsTarget ly (auth0Strip ly auth0).2) (WotsSkip.skipOK ly)) =
        ENNReal.ofReal (fmSR ly) :=
      failMass_decodeHWotsTargetS_eq ly _ hTgtLt
    have hcov : ∀ s, s < htMaxCtr ly → covL ly gd.posNat (wireHWots ly tree lf s curL curR) := by
      intro s hs
      exact ⟨s, curL, curR, lt_trans hs (htMaxCtr_lt_pow24 ly), by rw [hlfEq]⟩
    have hR : ∀ c' s u, s < htMaxCtr ly → Sub c0 gd.posNat (ly + 1) c' →
        Sub c0 gd.posNat (ly + 1) (c'.cacheQuery (wireHWots ly tree lf s curL curR) u) := by
      intro c' s u hs hsc
      exact Sub_cache hsc (Or.inr ⟨ly, by omega, hcov s hs⟩) u
    have hhinj : ∀ s s', s < htMaxCtr ly → s' < htMaxCtr ly →
        wireHWots ly tree lf s curL curR = wireHWots ly tree lf s' curL curR → s = s' := by
      intro s s' hs hs' heq
      have h16 : ly < 16 := lt_of_lt_of_le hly (by unfold D_LAYERS; decide)
      have htr : tree < 2 ^ 64 := htTree_lt (gd_posNat_lt_pow38 gd)
      have hlfl : lf < 4096 := by rw [hlfEq]; exact htLeaf_lt hly
      exact (wireHWots_inj h16 h16 htr htr hlfl hlfl
        (lt_trans hs (htMaxCtr_lt_pow24 ly)) (lt_trans hs' (htMaxCtr_lt_pow24 ly)) heq).2.2.2.1
    have hgs : ∀ c' ctr wdigs u, Sub c0 gd.posNat (ly + 1) c' →
        decodeHWotsTarget ly (auth0Strip ly auth0).2 u = some wdigs →
        V zSign (gCont (some (ctr, wdigs))) c' ≤
          zSign ^ htTreeCost ly * ENNReal.ofReal Xs := by
      intro c' ctr wdigs u hsc hdec
      let treeM : OracleComp HashSpec (Nat × Nat × Node × List Node × List Node × Node × Node) :=
        if ly < 3 then do
          let hh := htHeight ly
          let half := 2 ^ (hh - 1)
          let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) 0
          let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs (lf ^^^ 1) auth0 (hh - 1) half
          let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
          let layerChs := (if lf < half then lCh else rCh).getD []
          let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
          pure (ctr, (auth0Strip ly auth0).1, s1Nd, restChs, layerAuth.drop 1, lTop, rTop)
        else do
          let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
          let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
          pure (ctr, (auth0Strip ly auth0).1, s1Nd, restChs, l3Heap.authMid lf, 0, 0)
      change V zSign (treeM >>= fun res => k (some res)) c' ≤ zSign ^ htTreeCost ly * ENNReal.ofReal Xs
      have hv : wotsValidX ly wdigs :=
        ((decodeHWotsCarry_some_iff _ _ _ _).mp ((decodeHWotsTarget_some_iff _ _ _ _).mp hdec)).1
      have htreeOQ : OnlyQueries (fun q => queryTag q < 2) treeM := by
        dsimp only [treeM]
        by_cases hlt3 : ly < 3
        · rw [if_pos hlt3]
          exact onlyQueries_bind (onlyQueries_htSubtreeM _ _ _ _ _ _ _ _ _) fun _ =>
            onlyQueries_bind (onlyQueries_htSubtreeM _ _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
        · rw [if_neg hlt3]
          exact onlyQueries_bind (onlyQueries_htLeafSkipM _ _ _ _ _) fun _ => onlyQueries_pure _ _
      have htreeCB : ∀ h : Hash, compBlocks h treeM ≤ htTreeCost ly := by
        intro h
        dsimp only [treeM]
        by_cases hlt3 : ly < 3
        · rw [if_pos hlt3, compBlocks_bind, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact le_of_eq (compBlocks_htSubtreeM_pair h skSeed ly tree lf hlt3 wdigs hv (lf ^^^ 1)
            (gd_sib_lt_htN gd hly) auth0)
        · have hly3 : ly = 3 := by unfold D_LAYERS at hly; omega
          rw [if_neg hlt3, hly3, compBlocks_bind, compBlocks_pure, Nat.add_zero]
          exact le_of_eq (compBlocks_htLeafSkipM_3 h skSeed 0 lf wdigs (hly3 ▸ hv))
      refine (V_bind_le zSign treeM (fun res => k (some res)) c' (ENNReal.ofReal Xs) fun x hx =>
        hks x.1 x.2 (Sub_run htreeOQ (fun q hq => Or.inl hq) hsc x hx)).trans ?_
      exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign treeM (htTreeCost ly) htreeCB c') le_rfl
    change V zSign (WotsSkip.searchLoopSkip (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly (auth0Strip ly auth0).2) (WotsSkip.skipOK ly) (htMaxCtr ly) 0 WotsSkip.SKIP_K >>= gCont) c1 ≤ _
    split_ifs with hL0
    · have hfresh : ∀ s, 0 ≤ s → s < htMaxCtr ly → c1 (wireHWots ly tree lf s curL curR) = none := by
        intro s _ hs
        have hq := hcov s hs
        refine hsub1 _ (hfr hL0 _ hq) ?_
        rintro (ht | ⟨l', hl', hc'⟩)
        · have := queryTag_of_covL hq; simp [TAG_H_WOTS] at this; omega
        · exact covL_layer_ne hly hl' (gd_posNat_lt_pow38 gd) hq hc'
      have hv := V_searchLoopSkip_cont zSign (htSf ly) ((qNumB ly : ℝ≥0∞) / qDenB ly) one_le_zSign
        (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly (auth0Strip ly auth0).2) (WotsSkip.skipOK ly) (htMaxCtr ly)
        (fun c _ => blocks_wireHWots _ _ _ _ _ _) hhinj gCont
        (zSign ^ htTreeCost ly * ENNReal.ofReal Xs) (ENNReal.ofReal Xf)
        (Sub c0 gd.posNat (ly + 1)) hR (fun c' ctr v u hsc hdec _ => hgs c' ctr v u hsc hdec) hkf
        (by rw [hfmS]; exact htSf_stepS hly) (prob_skipBad_le ly _ hTgtLt hly)
        (htMaxCtr ly) 0 WotsSkip.SKIP_K (by omega) c1 (Sub_mono (by omega) hsub1) hfresh
      rwa [hfmS] at hv
    · have hgs2 : ∀ c' ctr wdigs u, Sub c0 gd.posNat (ly + 1) c' →
          decodeHWotsTarget ly (auth0Strip ly auth0).2 u = some wdigs →
          V zSign (gCont (some (ctr, wdigs))) c' ≤
            zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf :=
        fun c' ctr wdigs u hsc hdec => (hgs c' ctr wdigs u hsc hdec).trans le_self_add
      have hkf2 : ∀ c', Sub c0 gd.posNat (ly + 1) c' →
          V zSign (gCont none) c' ≤
            zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf :=
        fun c' hsc => (hkf c' hsc).trans le_add_self
      exact V_searchLoopSkip_crude zSign one_le_zSign (fun ctr => wireHWots ly tree lf ctr curL curR)
        (decodeHWotsTarget ly (auth0Strip ly auth0).2) (WotsSkip.skipOK ly) (htMaxCtr ly)
        (fun c _ => blocks_wireHWots _ _ _ _ _ _) gCont
        (zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf)
        (Sub c0 gd.posNat (ly + 1)) hR (fun c' ctr v u hsc hdec _ => hgs2 c' ctr v u hsc hdec) hkf2
        (htMaxCtr ly) 0 WotsSkip.SKIP_K (by omega) c1 (Sub_mono (by omega) hsub1)
  -- Combine outer auth0 cost `zSign ^ htSibCost ly` with `hcont` and convert to `ENNReal.ofReal (hbRec L0 ly Xs Xf)`!
  refine (V_bind_le zSign authM contM c boundCont fun x hx => hcont x.1 x.2 (hsubAfter x hx)).trans ?_
  refine (mul_le_mul' hVauth le_rfl).trans ?_
  dsimp only [boundCont]
  unfold hbRec
  split_ifs with hL0
  · have hLHS : zSign ^ htSibCost ly * (htSf ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Xs) +
        ((zSign * ENNReal.ofReal (fmSR ly)) ^ htMaxCtr ly +
          zSign ^ htMaxCtr ly * ((qNumB ly : ℝ≥0∞) / qDenB ly) ^ (SKIP_K + 1)) * ENNReal.ofReal Xf) =
        htSf ly * (zSign ^ (htSibCost ly + htTreeCost ly) * ENNReal.ofReal Xs) +
        (zSign ^ htSibCost ly * ((zSign * ENNReal.ofReal (fmSR ly)) ^ htMaxCtr ly +
          zSign ^ htMaxCtr ly * ((qNumB ly : ℝ≥0∞) / qDenB ly) ^ (SKIP_K + 1))) * ENNReal.ofReal Xf := by
      rw [pow_add]; ring
    rw [hLHS]
    rw [ENNReal.ofReal_add (by have := Sr_nonneg ly; have := zTr_nonneg ly; positivity)
          (by have := zSibR_nonneg ly; have := zRr_nonneg ly; have := qR7_nonneg ly; positivity),
      ENNReal.ofReal_mul (mul_nonneg (Sr_nonneg ly) (zTr_nonneg ly)),
      ENNReal.ofReal_mul (Sr_nonneg ly),
      ENNReal.ofReal_mul (by have := zSibR_nonneg ly; have := zRr_nonneg ly; have := qR7_nonneg ly; positivity)]
    refine add_le_add ?_ ?_
    · rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' (zSibTree_le hly) le_rfl)
    · exact mul_le_mul' (Fl_leS hly) le_rfl
  · have hLHS : zSign ^ htSibCost ly * (zSign ^ htMaxCtr ly * (zSign ^ htTreeCost ly * ENNReal.ofReal Xs + ENNReal.ofReal Xf)) =
        zSign ^ htMaxCtr ly * (zSign ^ (htSibCost ly + htTreeCost ly) * ENNReal.ofReal Xs + zSign ^ htSibCost ly * ENNReal.ofReal Xf) := by
      rw [pow_add]; ring
    rw [hLHS]
    rw [ENNReal.ofReal_mul (zRr_nonneg ly),
      ENNReal.ofReal_add (mul_nonneg (zTr_nonneg ly) hXs0) (mul_nonneg (zSibR_nonneg ly) hXf0),
      ENNReal.ofReal_mul (zTr_nonneg ly), ENNReal.ofReal_mul (zSibR_nonneg ly)]
    exact mul_le_mul' (zR_le hly) (add_le_add (mul_le_mul' (zSibTree_le hly) le_rfl)
      (mul_le_mul' (zSib_le hly) le_rfl))

/-- Full 4-layer attempt bound (`bgsSignFtsM` + HT layers `0..3`) followed by continuation `k`. -/
theorem V_signAttemptM_cont (skSeed : BitVec 128) (l3Heap : L3Heap) (r : RVal) (gd : GoodDigest)
    (c0 : RCache) (L0 : Nat)
    (hfr : ∀ ly, L0 ≤ ly → ly < D_LAYERS → ∀ q, covL ly gd.posNat q → c0 q = none)
    {γ : Type} (k : Sum Nat Sig → OracleComp HashSpec γ)
    (X : ℝ) (hX0 : 0 ≤ X)
    (hkf : ∀ ly c, ly < D_LAYERS → Sub c0 gd.posNat (ly + 1) c → V zSign (k (Sum.inl ly)) c ≤ ENNReal.ofReal X)
    (hks : ∀ sig c, V zSign (k (Sum.inr sig)) c ≤ 1) :
    V zSign (signAttemptM skSeed l3Heap r gd >>= k) c0 ≤ ENNReal.ofReal (zFr * hb4 L0 X) := by
  have hbRec_nn : ∀ l {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ hbRec L0 l a b := by
    intro l a b ha hb
    unfold hbRec; split_ifs <;>
      have := Sr_nonneg l <;> have := zTr_nonneg l <;> have := zSibR_nonneg l <;> have := zRr_nonneg l <;> have := qR7_nonneg l <;> positivity
  have hb3_nn : 0 ≤ hbRec L0 3 1 X := hbRec_nn 3 zero_le_one hX0
  have hb2_nn : 0 ≤ hbRec L0 2 (hbRec L0 3 1 X) X := hbRec_nn 2 hb3_nn hX0
  have hb1_nn : 0 ≤ hbRec L0 1 (hbRec L0 2 (hbRec L0 3 1 X) X) X := hbRec_nn 1 hb2_nn hX0
  have hb0_nn : 0 ≤ hb4 L0 X := hbRec_nn 0 hb1_nn hX0
  unfold signAttemptM
  dsimp only
  rw [bind_assoc]
  have hVbgs : V zSign (bgsSignFtsM skSeed gd) c0 ≤ ENNReal.ofReal zFr :=
    (V_of_compBlocks_le zSign one_le_zSign (bgsSignFtsM skSeed gd) BGS_SIGN_BLOCKS
      (fun h => le_of_eq (compBlocks_bgsSignFtsM h skSeed gd)) c0).trans zF_le
  rw [ENNReal.ofReal_mul zFr_nonneg]
  refine (V_bind_le zSign (bgsSignFtsM skSeed gd) _ c0 (ENNReal.ofReal (hb4 L0 X)) ?_).trans
    (mul_le_mul' hVbgs le_rfl)
  intro bgsRes hbgsMem
  have hsub0 : Sub c0 gd.posNat 0 bgsRes.2 :=
    Sub_run (onlyQueries_bgsSignFtsM skSeed gd) (fun q hq => Or.inl hq) (Sub_refl c0 gd.posNat 0) bgsRes hbgsMem
  rcases bgsRes with ⟨⟨⟨bgsL, bgsR⟩, step1Guard, bgsEdges, bgsMerkle⟩, c1⟩
  dsimp only at hsub0 ⊢
  rw [bind_assoc]
  -- Layer 0
  apply V_signHtLayerM_cont skSeed l3Heap gd 0 (by decide) bgsL bgsR c0 L0 (fun h => hfr 0 h (by decide)) _
    (hbRec L0 1 (hbRec L0 2 (hbRec L0 3 1 X) X) X) X hb1_nn hX0 _ _ c1 hsub0
  · rintro ⟨r0, a0, s0, c0l, m0, l0, r0n⟩ c2 hsub1
    dsimp only
    rw [bind_assoc]
    -- Layer 1
    apply V_signHtLayerM_cont skSeed l3Heap gd 1 (by decide) l0 r0n c0 L0 (fun h => hfr 1 h (by decide)) _
      (hbRec L0 2 (hbRec L0 3 1 X) X) X hb2_nn hX0 _ _ c2 hsub1
    · rintro ⟨r1, a1, s1, c1l, m1, l1, r1n⟩ c3 hsub2
      dsimp only
      rw [bind_assoc]
      -- Layer 2
      apply V_signHtLayerM_cont skSeed l3Heap gd 2 (by decide) l1 r1n c0 L0 (fun h => hfr 2 h (by decide)) _
        (hbRec L0 3 1 X) X hb3_nn hX0 _ _ c3 hsub2
      · rintro ⟨r2, a2, s2, c2l, m2, l2, r2n⟩ c4 hsub3
        dsimp only
        rw [bind_assoc]
        -- Layer 3
        apply V_signHtLayerM_cont skSeed l3Heap gd 3 (by decide) l2 r2n c0 L0 (fun h => hfr 3 h (by decide)) _
          1 X zero_le_one hX0 _ _ c4 hsub3
        · rintro ⟨r3, a3, s3, c3l, m3, _, _⟩ c5 _
          dsimp only; rw [pure_bind, ENNReal.ofReal_one]; exact hks _ c5
        · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 3 c' (by decide) hc'
      · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 2 c' (by decide) hc'
    · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 1 c' (by decide) hc'
  · intro c' hc'; dsimp only; rw [pure_bind]; exact hkf 0 c' (by decide) hc'

/-! ### 4. `LoopInv` & `GoodDigest` Counting Helpers -/

/-- Exact fraction counting over `GoodDigest` (`HTPos × BgsChoice`). -/
private theorem sum_goodDigest_indicator_lf3 (x : Nat) :
    ((Finset.univ.filter fun gd : GoodDigest => gd.lf3.val = x).card : Nat) * 416 ≤ Fintype.card GoodDigest := by
  by_cases hx : x < 416
  · let e : {gd : GoodDigest // gd.lf3.val = x} ≃
        Fin (htN 0) × Fin (htN 1) × Fin (htN 2) × BgsChoice := {
      toFun := fun ⟨gd, _⟩ => (gd.lf0, gd.lf1, gd.lf2, gd.bgs)
      invFun := fun ⟨l0, l1, l2, b⟩ =>
        ⟨⟨l0, l1, l2, ⟨x, hx⟩, b.uInit, b.leaves0, b.leaf11, b.rk0, b.rkM, b.rk11⟩, rfl⟩
      left_inv := fun ⟨gd, hgd⟩ => by
        apply Subtype.ext
        rcases gd with ⟨l0, l1, l2, l3, u, ls, l11, r0, rM, r11⟩
        have h3 : (⟨x, hx⟩ : Fin (htN 3)) = l3 := Fin.ext hgd.symm
        simp only [GoodDigest.bgs, h3]
      right_inv := fun ⟨_, _, _, _⟩ => rfl
    }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, card_bgsChoice,
      card_goodDigest]
    unfold HT_INST htN; ring_nf; exact le_rfl
  · have hemp : Finset.univ.filter (fun gd : GoodDigest => gd.lf3.val = x) = ∅ := by
      ext gd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; have := gd.lf3.isLt; simp [htN] at this; omega
    rw [hemp, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _

private theorem sum_goodDigest_indicator_lf321 (x y z : Nat) :
    ((Finset.univ.filter fun gd : GoodDigest => gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z).card : Nat) *
        (416 * 512 * 1024) ≤ Fintype.card GoodDigest := by
  by_cases hxyz : x < 416 ∧ y < 512 ∧ z < 1024
  · obtain ⟨hx, hy, hz⟩ := hxyz
    let e : {gd : GoodDigest // gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z} ≃
        Fin (htN 0) × BgsChoice := {
      toFun := fun ⟨gd, _⟩ => (gd.lf0, gd.bgs)
      invFun := fun ⟨l0, b⟩ =>
        ⟨⟨l0, ⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩, b.uInit, b.leaves0, b.leaf11, b.rk0, b.rkM, b.rk11⟩,
         ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨gd, h3, h2, h1⟩ => by
        apply Subtype.ext
        rcases gd with ⟨l0, l1, l2, l3, u, ls, l11, r0, rM, r11⟩
        have h1' : (⟨z, hz⟩ : Fin (htN 1)) = l1 := Fin.ext h1.symm
        have h2' : (⟨y, hy⟩ : Fin (htN 2)) = l2 := Fin.ext h2.symm
        have h3' : (⟨x, hx⟩ : Fin (htN 3)) = l3 := Fin.ext h3.symm
        simp only [GoodDigest.bgs, h1', h2', h3']
      right_inv := fun ⟨_, _⟩ => rfl
    }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
      card_bgsChoice, card_goodDigest]
    unfold HT_INST htN; ring_nf; exact le_rfl
  · have hemp : Finset.univ.filter (fun gd : GoodDigest => gd.lf3.val = x ∧ gd.lf2.val = y ∧ gd.lf1.val = z) = ∅ := by
      ext gd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h3, h2, h1⟩
      have := gd.lf3.isLt; have := gd.lf2.isLt; have := gd.lf1.isLt; simp [htN] at *; omega
    rw [hemp, Finset.card_empty, Nat.zero_mul]; exact Nat.zero_le _

private theorem card_filter_contains_le {α β : Type} [Fintype α] [DecidableEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (M N : Nat) (h1 : ∀ x : β, (Finset.univ.filter fun a : α => f a == x).card * M ≤ N)
    (xs : List β) :
    (Finset.univ.filter fun a : α => xs.contains (f a)).card * M ≤ xs.length * N := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hsub : Finset.univ.filter (fun a : α => (x :: rest).contains (f a)) ⊆
        Finset.univ.filter (fun a : α => f a == x) ∪
        Finset.univ.filter (fun a : α => rest.contains (f a)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.contains_eq_mem, decide_eq_true_eq,
        List.mem_cons, beq_iff_eq, Finset.mem_union] at ha ⊢
      exact ha
    have hcu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hm := Nat.mul_le_mul_right M hcu
    rw [Nat.add_mul] at hm
    have hx := h1 x
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem card_filter_mono {α : Type} [Fintype α]
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ a, p a → q a) :
    (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
  Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h a (Finset.mem_filter.mp ha).2⟩

private theorem card_filter_or_le {α : Type} [Fintype α] [DecidableEq α]
    (p q : α → Bool) :
    (Finset.univ.filter fun a : α => p a || q a).card ≤
      (Finset.univ.filter fun a : α => p a).card + (Finset.univ.filter fun a : α => q a).card := by
  have hsub : Finset.univ.filter (fun a : α => p a || q a) ⊆
      Finset.univ.filter (fun a : α => p a) ∪ Finset.univ.filter (fun a : α => q a) := by
    intro a h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, Finset.mem_union] at h ⊢
    exact h
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem card_skip_le (badL3 : List Nat) (badL2 : List (Nat × Nat)) :
    (Finset.univ.filter fun gd : GoodDigest =>
        badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card * 416 ≤
      (badL3.length + badL2.length) * Fintype.card GoodDigest := by
  have hcu := card_filter_or_le
    (fun gd : GoodDigest => badL3.contains gd.lf3.val)
    (fun gd : GoodDigest => badL2.contains (gd.lf3.val, gd.lf2.val))
  have h1 := card_filter_contains_le (fun gd : GoodDigest => gd.lf3.val) 416 (Fintype.card GoodDigest)
    (fun x => (Nat.mul_le_mul_right 416
        (card_filter_mono (fun gd : GoodDigest => (gd.lf3.val == x) = true)
          (fun gd : GoodDigest => gd.lf3.val = x) (fun _ h => beq_iff_eq.mp h))).trans
      (sum_goodDigest_indicator_lf3 x)) badL3
  have h2 := card_filter_contains_le (fun gd : GoodDigest => (gd.lf3.val, gd.lf2.val)) 416 (Fintype.card GoodDigest)
    (fun p => (Nat.mul_le_mul_right 416
        (card_filter_mono (fun gd : GoodDigest => ((gd.lf3.val, gd.lf2.val) == p) = true)
          (fun gd : GoodDigest => gd.lf3.val = p.1) (fun _ h => congrArg Prod.fst (beq_iff_eq.mp h)))).trans
      (sum_goodDigest_indicator_lf3 p.1)) badL2
  have hm := Nat.mul_le_mul_right 416 hcu
  rw [Nat.add_mul] at hm
  rw [Nat.add_mul]
  exact Nat.le_trans hm (Nat.add_le_add h1 h2)

private theorem card_danger_le (dangerL1 : List (Nat × Nat × Nat)) :
    (Finset.univ.filter fun gd : GoodDigest =>
        dangerL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card * (416 * 512 * 1024) ≤
      dangerL1.length * Fintype.card GoodDigest :=
  card_filter_contains_le (fun gd : GoodDigest => (gd.lf3.val, gd.lf2.val, gd.lf1.val))
    (416 * 512 * 1024) (Fintype.card GoodDigest)
    (fun p => (Nat.mul_le_mul_right (416 * 512 * 1024)
        (card_filter_mono (fun gd : GoodDigest => ((gd.lf3.val, gd.lf2.val, gd.lf1.val) == p) = true)
          (fun gd : GoodDigest => gd.lf3.val = p.1 ∧ gd.lf2.val = p.2.1 ∧ gd.lf1.val = p.2.2)
          (fun _ h => by
            have h' := beq_iff_eq.mp h
            exact ⟨congrArg Prod.fst h', congrArg (fun q => q.2.1) h', congrArg (fun q => q.2.2) h'⟩))).trans
      (sum_goodDigest_indicator_lf321 p.1 p.2.1 p.2.2)) dangerL1

/-- Loop invariant for `signTryLoopMemo` at step `(trial, rejCnt, badL3, badL2)` and cache `c`. -/
structure LoopInv (r0 : RVal) (msg : Message) (trial rejCnt : Nat)
    (badL3 : List Nat) (badL2 : List (Nat × Nat)) (c : RCache) : Prop where
  hMsgFresh : ∀ s, trial ≤ s → s < M_FTS → c (wireHMsg (rAt r0 s) msg) = none
  hL3Fresh  : ∀ gd : GoodDigest, ¬ badL3.contains gd.lf3.val →
      ∀ q, covL 3 gd.posNat q → c q = none
  hL2Fresh  : ∀ gd : GoodDigest, ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) →
      ∀ q, covL 2 gd.posNat q → c q = none
  hDanger   : ∃ dangerL1 : List (Nat × Nat × Nat),
      dangerL1.length ≤ rejCnt ∧
      ∀ gd : GoodDigest,
        ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) →
        ¬ dangerL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) →
        ∀ ly < 2, ∀ q, covL ly gd.posNat q → c q = none
  hSkipLen  : badL3.length + badL2.length ≤ rejCnt

private theorem gd_prefix_eq_of_lf3 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 3 = gd'.posNat / 2 ^ htBitOffset 3) :
    gd.lf3.val = gd'.lf3.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  have h0' := gd'.lf0.isLt; have h1' := gd'.lf1.isLt; have h2' := gd'.lf2.isLt; have h3' := gd'.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htBitOffset, htN] at h h0 h1 h2 h3 h0' h1' h2' h3'
  omega

private theorem gd_prefix_eq_of_lf2 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 2 = gd'.posNat / 2 ^ htBitOffset 2) :
    gd.lf3.val = gd'.lf3.val ∧ gd.lf2.val = gd'.lf2.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  have h0' := gd'.lf0.isLt; have h1' := gd'.lf1.isLt; have h2' := gd'.lf2.isLt; have h3' := gd'.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htBitOffset, htN] at h h0 h1 h2 h3 h0' h1' h2' h3'
  omega

private theorem gd_prefix_eq_of_lf1 (gd gd' : GoodDigest) (h : gd.posNat / 2 ^ htBitOffset 1 = gd'.posNat / 2 ^ htBitOffset 1) :
    gd.lf3.val = gd'.lf3.val ∧ gd.lf2.val = gd'.lf2.val ∧ gd.lf1.val = gd'.lf1.val := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  have h0' := gd'.lf0.isLt; have h1' := gd'.lf1.isLt; have h2' := gd'.lf2.isLt; have h3' := gd'.lf3.isLt
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat, htBitOffset, htN] at h h0 h1 h2 h3 h0' h1' h2' h3'
  omega

private theorem rAt_inj {r0 : RVal} {s s' : Nat} (hs : s < M_FTS) (hs' : s' < M_FTS)
    (heq : rAt r0 s = rAt r0 s') : s = s' := by
  unfold rAt at heq
  have h297 : s < 2 ^ R_BITS := lt_trans hs (by decide)
  have h297' : s' < 2 ^ R_BITS := lt_trans hs' (by decide)
  have hsub : BitVec.ofNat R_BITS s = BitVec.ofNat R_BITS s' := add_left_cancel heq
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h297, Nat.mod_eq_of_lt h297'] at hnat
  exact hnat

private theorem LoopInv.cacheHMsg {r0 : RVal} {msg : Message} {trial rejCnt : Nat}
    {badL3 : List Nat} {badL2 : List (Nat × Nat)} {c : RCache}
    (hinv : LoopInv r0 msg trial rejCnt badL3 badL2 c) (ht : trial < M_FTS) (u : BitVec 256) :
    LoopInv r0 msg (trial + 1) rejCnt badL3 badL2 (c.cacheQuery (wireHMsg (rAt r0 trial) msg) u) := by
  have hneMsg : ∀ s, trial + 1 ≤ s → s < M_FTS → wireHMsg (rAt r0 s) msg ≠ wireHMsg (rAt r0 trial) msg := by
    intro s hs hsb heq
    have := rAt_inj hsb ht (wireHMsg_inj heq).1; omega
  have hneWots : ∀ l pos q, covL l pos q → q ≠ wireHMsg (rAt r0 trial) msg := by
    intro l pos q hq heq
    have h1 := queryTag_of_covL hq
    rw [heq, queryTag_wireHMsg] at h1; simp [TAG_H_MSG, TAG_H_WOTS] at h1
  refine ⟨fun s hs hsb => by rw [QueryCache.cacheQuery_of_ne _ _ (hneMsg s hs hsb)]; exact hinv.hMsgFresh s (by omega) hsb,
    fun gd h3 q hq => by rw [QueryCache.cacheQuery_of_ne _ _ (hneWots _ _ _ hq)]; exact hinv.hL3Fresh gd h3 q hq,
    fun gd h23 q hq => by rw [QueryCache.cacheQuery_of_ne _ _ (hneWots _ _ _ hq)]; exact hinv.hL2Fresh gd h23 q hq,
    ?_, hinv.hSkipLen⟩
  obtain ⟨dL1, hdLen, hdFr⟩ := hinv.hDanger
  exact ⟨dL1, hdLen, fun gd h23 hd ly hly q hq => by
    rw [QueryCache.cacheQuery_of_ne _ _ (hneWots _ _ _ hq)]; exact hdFr gd h23 hd ly hly q hq⟩

private theorem LoopInv.afterReject {r0 : RVal} {msg : Message} {trial rejCnt : Nat}
    {badL3 : List Nat} {badL2 : List (Nat × Nat)} {c0 c : RCache}
    (hinv : LoopInv r0 msg (trial + 1) rejCnt badL3 badL2 c0)
    (gd : GoodDigest) {ly : Nat} (hly : ly < D_LAYERS) (hsub : Sub c0 gd.posNat (ly + 1) c) :
    let badL3' := if ly = 3 then gd.lf3.val :: badL3 else badL3
    let badL2' := if ly = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
    LoopInv r0 msg (trial + 1) (rejCnt + 1) badL3' badL2' c := by
  dsimp only
  have hSubKeep : ∀ q, c0 q = none → queryTag q ≥ 2 → (∀ l' ≤ ly, ¬ covL l' gd.posNat q) → c q = none := by
    intro q hc0 htag hnc
    refine hsub q hc0 ?_
    rintro (hlt2 | ⟨l', hl', hcov⟩)
    · omega
    · exact hnc l' (by omega) hcov
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hsb
    refine hSubKeep _ (hinv.hMsgFresh s hs hsb) (by rw [queryTag_wireHMsg]; decide) fun l' _ hcov => ?_
    have h1 := queryTag_of_covL hcov; rw [queryTag_wireHMsg] at h1; simp [TAG_H_MSG, TAG_H_WOTS] at h1
  · intro gd' hnot3 q hq
    have hnot3_old : ¬ badL3.contains gd'.lf3.val := by
      split_ifs at hnot3 with h3
      · intro hm; exact hnot3 (by simp [List.contains_eq_mem] at hm ⊢; exact Or.inr hm)
      · exact hnot3
    refine hSubKeep q (hinv.hL3Fresh gd' hnot3_old q hq) (by rw [queryTag_of_covL hq]; decide) fun l' hl' hcov => ?_
    have hinj := covL_inj (by decide) (by unfold D_LAYERS at hly ⊢; omega) (gd_posNat_lt_pow38 gd')
      (gd_posNat_lt_pow38 gd) hq hcov
    have hl'3 : l' = 3 := hinj.1.symm
    have hly3 : ly = 3 := by unfold D_LAYERS at hly; omega
    subst hly3
    have heq3 := gd_prefix_eq_of_lf3 gd' gd hinj.2
    simp only [↓reduceIte, List.contains_eq_mem, List.mem_cons, decide_eq_true_eq] at hnot3
    exact hnot3 (Or.inl heq3)
  · intro gd' hnot23 q hq
    have hnot23_old : ¬ (badL3.contains gd'.lf3.val || badL2.contains (gd'.lf3.val, gd'.lf2.val)) := by
      intro hm; apply hnot23
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm ⊢
      rcases hm with h3 | h2
      · left; split_ifs <;> simp [h3]
      · right; split_ifs <;> simp [h2]
    refine hSubKeep q (hinv.hL2Fresh gd' hnot23_old q hq) (by rw [queryTag_of_covL hq]; decide) fun l' hl' hcov => ?_
    have hinj := covL_inj (by decide) (by unfold D_LAYERS at hly ⊢; omega) (gd_posNat_lt_pow38 gd')
      (gd_posNat_lt_pow38 gd) hq hcov
    have hl'2 : l' = 2 := hinj.1.symm
    have ⟨heq3, heq2⟩ := gd_prefix_eq_of_lf2 gd' gd hinj.2
    have hge2 : ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
    rcases hge2 with rfl | rfl
    · simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem,
        List.mem_cons, decide_eq_true_eq, Prod.mk.injEq] at hnot23
      exact hnot23 (Or.inr (Or.inl ⟨heq3, heq2⟩))
    · simp only [↓reduceIte, show (3 : Nat) ≠ 2 by decide, Bool.or_eq_true, List.contains_eq_mem,
        List.mem_cons, decide_eq_true_eq] at hnot23
      exact hnot23 (Or.inl (Or.inl heq3))
  · obtain ⟨dL1, hdLen, hdFr⟩ := hinv.hDanger
    let dL1' := if ly < 2 then (gd.lf3.val, gd.lf2.val, gd.lf1.val) :: dL1 else dL1
    have hdLen' : dL1'.length ≤ rejCnt + 1 := by
      dsimp only [dL1']
      split_ifs
      · simp only [List.length_cons]; omega
      · exact Nat.le_succ_of_le hdLen
    refine ⟨dL1', hdLen', ?_⟩
    intro gd' hnot23 hnotD ly' hly' q hq
    have hnot23_old : ¬ (badL3.contains gd'.lf3.val || badL2.contains (gd'.lf3.val, gd'.lf2.val)) := by
      intro hm; apply hnot23
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm ⊢
      rcases hm with h3 | h2
      · left; split_ifs <;> simp [h3]
      · right; split_ifs <;> simp [h2]
    have hnotD_old : ¬ dL1.contains (gd'.lf3.val, gd'.lf2.val, gd'.lf1.val) := by
      intro hm; apply hnotD
      dsimp only [dL1']
      split_ifs
      · simp only [List.contains_eq_mem, List.mem_cons, decide_eq_true_eq] at hm ⊢; exact Or.inr hm
      · exact hm
    refine hSubKeep q (hdFr gd' hnot23_old hnotD_old ly' hly' q hq)
      (by rw [queryTag_of_covL hq]; decide) fun l' hl' hcov => ?_
    have hinj := covL_inj (by unfold D_LAYERS; omega) (by unfold D_LAYERS at hly ⊢; omega)
      (gd_posNat_lt_pow38 gd') (gd_posNat_lt_pow38 gd) hq hcov
    have heqL : l' = ly' := hinj.1.symm
    have hpref1 := prefix_mono (by omega : ly' ≤ 1) (by decide) hinj.2
    have ⟨heq3, heq2, heq1⟩ := gd_prefix_eq_of_lf1 gd' gd hpref1
    by_cases hlt2 : ly < 2
    · simp only [dL1', hlt2, ↓reduceIte, List.contains_eq_mem, List.mem_cons, decide_eq_true_eq,
        Prod.mk.injEq] at hnotD
      exact hnotD (Or.inl ⟨heq3, heq2, heq1⟩)
    · have h23 : ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
      rcases h23 with rfl | rfl
      · simp only [show (2 : Nat) ≠ 3 by decide, ↓reduceIte, Bool.or_eq_true, List.contains_eq_mem,
          List.mem_cons, decide_eq_true_eq, Prod.mk.injEq] at hnot23
        exact hnot23 (Or.inr (Or.inl ⟨heq3, heq2⟩))
      · simp only [↓reduceIte, show (3 : Nat) ≠ 2 by decide, Bool.or_eq_true, List.contains_eq_mem,
          List.mem_cons, decide_eq_true_eq] at hnot23
        exact hnot23 (Or.inl (Or.inl heq3))
  · have := hinv.hSkipLen
    split_ifs <;> simp <;> omega

/-! ### 5. Main Loop Induction & Final `V_signIdeal_le` (`≤ 2^16`) -/

theorem V_signTryLoopMemo_le (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2 c,
      trial + fuel ≤ M_FTS → rejCnt ≤ REJ_CAP →
      LoopInv r0 msg trial rejCnt badL3 badL2 c →
      V zSign (signTryLoopMemo skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2) c ≤
        (Ujt rejCnt : ENNReal) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rejCnt badL3 badL2 c _ _ _
    simp only [signTryLoopMemo, V_pure]
    exact_mod_cast one_le_Ujt rejCnt
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2 c htb hrej hinv
    have hrej20 : rejCnt < 30 := by unfold REJ_CAP at hrej; omega
    let targetFn : Nat → Nat := fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2
    have htf : ∀ lf3 < htN 3, targetFn lf3 < HMSG_T_MSG := fun _ _ => by
      unfold targetFn authTopStrip; exact Nat.mod_lt _ (by decide)
    unfold signTryLoopMemo
    rw [V_query, blocks_wireHMsg, pow_one, expectedValue_ro_fresh _ _ (hinv.hMsgFresh trial le_rfl (by omega))]
    -- Split uniform `BitVec 256` expectation into `none` (`failMass`) + sum over `GoodDigest`!
    obtain ⟨dL1, hdLen, hdFr⟩ := hinv.hDanger
    let c' (u : BitVec 256) : RCache := c.cacheQuery (wireHMsg (rAt r0 trial) msg) u
    let step (u : BitVec 256) : ENNReal :=
      V zSign (match decodeHMsgTarget targetFn u with
        | none => signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
        | some gd =>
          if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then
            signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
          else
            signAttemptM skSeed l3Heap (rAt r0 trial) gd >>= fun res =>
              match res with
              | Sum.inr sig => pure (some sig)
              | Sum.inl failedLayer =>
                let badL3' := if failedLayer = 3 then gd.lf3.val :: badL3 else badL3
                let badL2' := if failedLayer = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
                let rejCnt' := rejCnt + 1
                if rejCnt' > REJ_CAP then pure none
                else signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt' badL3' badL2') (c' u)
    let gdBnd (gd : GoodDigest) : ENNReal :=
      if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then
        (Ujt rejCnt : ENNReal)
      else if dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) then
        ENNReal.ofReal (zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)))
      else
        ENNReal.ofReal (zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)))
    have hstepLe : ∀ u : BitVec 256, step u ≤
        (if decodeHMsgTarget targetFn u = none then (Ujt rejCnt : ENNReal) else 0) +
        (match decodeHMsgTarget targetFn u with | some gd => gdBnd gd | none => 0) := by
      intro u
      have hinv' := hinv.cacheHMsg (by omega) u
      cases hdec : decodeHMsgTarget targetFn u with
      | none =>
        simp only [step, hdec, ↓reduceIte, add_zero]
        exact ih (trial + 1) rejCnt badL3 badL2 (c' u) (by omega) hrej hinv'
      | some gd =>
        simp only [step, hdec, reduceCtorEq, ↓reduceIte, zero_add]
        by_cases hskip : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
        · simp only [gdBnd, hskip, ↓reduceIte]
          exact ih (trial + 1) rejCnt badL3 badL2 (c' u) (by omega) hrej hinv'
        · have hnotSkip : ¬ (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) := by
            simpa using hskip
          simp only [gdBnd, hskip, Bool.false_eq_true, ↓reduceIte]
          let kAtt : Sum Nat Sig → OracleComp HashSpec (Option Sig) := fun res =>
            match res with
            | Sum.inr sig => pure (some sig)
            | Sum.inl failedLayer =>
              let badL3' := if failedLayer = 3 then gd.lf3.val :: badL3 else badL3
              let badL2' := if failedLayer = 2 then (gd.lf3.val, gd.lf2.val) :: badL2 else badL2
              let rejCnt' := rejCnt + 1
              if rejCnt' > REJ_CAP then pure none
              else signTryLoopMemo skSeed msg l3Heap r0 fuel (trial + 1) rejCnt' badL3' badL2'
          have hcontFail : ∀ ly c1, ly < D_LAYERS → Sub (c' u) gd.posNat (ly + 1) c1 →
              V zSign (kAtt (Sum.inl ly)) c1 ≤ ENNReal.ofReal (Ujt (rejCnt + 1) : ℝ) := by
            intro ly c1 hly hsub1
            dsimp only [kAtt]
            rw [ENNReal.ofReal_natCast]
            by_cases hcap : rejCnt + 1 > REJ_CAP
            · rw [if_pos hcap]; simp only [V_pure]; exact_mod_cast one_le_Ujt (rejCnt + 1)
            · rw [if_neg hcap]
              exact ih (trial + 1) (rejCnt + 1) _ _ c1 (by omega) (by omega)
                (hinv'.afterReject gd hly hsub1)
          have hcontSucc : ∀ sig c1, V zSign (kAtt (Sum.inr sig)) c1 ≤ 1 := fun _ _ => by simp [kAtt]
          by_cases hdang : dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) = true
          · simp only [hdang, ↓reduceIte]
            have hfr2 : ∀ ly, 2 ≤ ly → ly < D_LAYERS → ∀ q, covL ly gd.posNat q → c' u q = none := by
              intro ly h2 hly q hq
              have h23 : ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
              rcases h23 with rfl | rfl
              · exact hinv'.hL2Fresh gd hnotSkip q hq
              · exact hinv'.hL3Fresh gd (fun h => hnotSkip (by rw [h]; rfl)) q hq
            refine (V_signAttemptM_cont skSeed l3Heap (rAt r0 trial) gd (c' u) 2 hfr2 kAtt
              (Ujt (rejCnt + 1) : ℝ) (Nat.cast_nonneg _) hcontFail hcontSucc).trans ?_
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb4_2_le (Nat.cast_nonneg _)) zFr_nonneg)
          · simp only [hdang, Bool.false_eq_true, ↓reduceIte]
            have hnotD : ¬ dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) := by simpa using hdang
            have hfr0 : ∀ ly, 0 ≤ ly → ly < D_LAYERS → ∀ q, covL ly gd.posNat q → c' u q = none := by
              intro ly _ hly q hq
              have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by unfold D_LAYERS at hly; omega
              rcases hcases with rfl | rfl | rfl | rfl
              · have hneW : q ≠ wireHMsg (rAt r0 trial) msg := by
                  intro heq; have := queryTag_of_covL hq; rw [heq, queryTag_wireHMsg] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this
                dsimp only [c']
                rw [QueryCache.cacheQuery_of_ne _ _ hneW]
                exact hdFr gd hnotSkip hnotD 0 (by decide) q hq
              · have hneW : q ≠ wireHMsg (rAt r0 trial) msg := by
                  intro heq; have := queryTag_of_covL hq; rw [heq, queryTag_wireHMsg] at this; simp [TAG_H_MSG, TAG_H_WOTS] at this
                dsimp only [c']
                rw [QueryCache.cacheQuery_of_ne _ _ hneW]
                exact hdFr gd hnotSkip hnotD 1 (by decide) q hq
              · exact hinv'.hL2Fresh gd hnotSkip q hq
              · exact hinv'.hL3Fresh gd (fun h => hnotSkip (by rw [h]; rfl)) q hq
            refine (V_signAttemptM_cont skSeed l3Heap (rAt r0 trial) gd (c' u) 0 hfr0 kAtt
              (Ujt (rejCnt + 1) : ℝ) (Nat.cast_nonneg _) hcontFail hcontSucc).trans ?_
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hb4_0_le (Nat.cast_nonneg _)) zFr_nonneg)
    -- Sum `hstepLe` over uniform `u : BitVec 256`
    have hev : expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) step ≤
        failMass (decodeHMsgTarget targetFn) * (Ujt rejCnt : ENNReal) +
        ((HMSG_MULT : ENNReal) / 2 ^ 256) * ∑ gd : GoodDigest, gdBnd gd := by
      refine (expectedValue_mono _ hstepLe).trans ?_
      rw [expectedValue_add]
      refine add_le_add ?_ ?_
      · rw [expectedValue_def, tsum_fintype]
        simp only [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat,
          mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, failMass, div_eq_mul_inv]
        ring_nf; exact le_rfl
      · rw [expectedValue_def, tsum_fintype]
        simp only [probOutput_uniformSample, card_bitVec_any, Nat.cast_pow, Nat.cast_ofNat]
        rw [← Finset.mul_sum,
          show (∑ i : BitVec 256, match decodeHMsgTarget targetFn i with | some gd => gdBnd gd | none => 0) =
            HMSG_MULT • ∑ gd : GoodDigest, gdBnd gd from sum_decodeHMsgTarget_eq targetFn htf gdBnd,
          nsmul_eq_mul, div_eq_mul_inv, mul_comm ((2 : ENNReal) ^ 256)⁻¹, mul_assoc]
        ring_nf; exact le_rfl
    -- Bound `∑ gd : GoodDigest, gdBnd gd` by `(card_skip / 416) * U_j + |GD| * HB0 + (card_danger / (416*512*1024)) * HB2`!
    let A0 : ENNReal := ENNReal.ofReal (zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)))
    let A2 : ENNReal := ENNReal.ofReal (zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)))
    have hsumGd : ∑ gd : GoodDigest, gdBnd gd ≤
        ((Finset.univ.filter fun gd : GoodDigest =>
            badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card : ENNReal) * (Ujt rejCnt : ENNReal) +
        (Fintype.card GoodDigest : ENNReal) * A0 +
        ((Finset.univ.filter fun gd : GoodDigest =>
            dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card : ENNReal) * A2 := by
      have hpt : ∀ gd : GoodDigest, gdBnd gd ≤
          (if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then (Ujt rejCnt : ENNReal) else 0) +
          A0 +
          (if dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val) then A2 else 0) := by
        intro gd; unfold gdBnd
        split_ifs
        · exact le_self_add.trans le_self_add
        · simp only [add_zero]; exact le_self_add
        · simp only [zero_add]; exact le_add_self
        · simp only [zero_add, add_zero]; exact le_rfl
      refine (Finset.sum_le_sum fun gd _ => hpt gd).trans ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact le_rfl
    -- Convert everything to `ENNReal.ofReal` and close with `levelOK_real hrej20`!
    have hgdCard : ((HMSG_MULT : ENNReal) / 2 ^ 256) * (Fintype.card GoodDigest : ENNReal) =
        ENNReal.ofReal pAccR := by
      rw [card_goodDigest, div_eq_mul_inv, mul_comm ((HMSG_MULT : ENNReal)), mul_assoc,
        ← Nat.cast_mul, mul_comm HMSG_MULT, hmsg_pass_factor, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h256 : (2 : ENNReal) ^ 256 = (2 : ENNReal) ^ 82 * (HMSG_DEN_174 : ENNReal) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
      rw [h256, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), mul_left_comm,
        ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp),
        one_mul, mul_comm, ← div_eq_mul_inv, pAccR, ENNReal.ofReal_div_of_pos (by unfold HMSG_DEN_174; positivity)]
      simp
    have hskipReal : ((HMSG_MULT : ENNReal) / 2 ^ 256) *
        ((Finset.univ.filter fun gd : GoodDigest =>
            badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card : ENNReal) ≤
        ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / 416)) := by
      have hc := (card_skip_le badL3 badL2).trans (Nat.mul_le_mul_right _ hinv.hSkipLen)
      have hcE : ((Finset.univ.filter fun gd : GoodDigest =>
            badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)).card : ENNReal) ≤
          ((rejCnt : ENNReal) / 416) * (Fintype.card GoodDigest : ENNReal) := by
        rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        exact_mod_cast hc
      refine (mul_le_mul' le_rfl hcE).trans ?_
      rw [mul_left_comm, hgdCard, ENNReal.ofReal_mul pAccR_nonneg,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_comm]
    have hdangReal : ((HMSG_MULT : ENNReal) / 2 ^ 256) *
        ((Finset.univ.filter fun gd : GoodDigest =>
            dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card : ENNReal) ≤
        ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / (416 * 512 * 1024))) := by
      have hc := (card_danger_le dL1).trans (Nat.mul_le_mul_right _ hdLen)
      have hcE : ((Finset.univ.filter fun gd : GoodDigest =>
            dL1.contains (gd.lf3.val, gd.lf2.val, gd.lf1.val)).card : ENNReal) ≤
          ((rejCnt : ENNReal) / (416 * 512 * 1024)) * (Fintype.card GoodDigest : ENNReal) := by
        rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        exact_mod_cast hc
      refine (mul_le_mul' le_rfl hcE).trans ?_
      rw [mul_left_comm, hgdCard, ENNReal.ofReal_mul pAccR_nonneg,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast,
        show ENNReal.ofReal (416 * 512 * 1024 : ℝ) = (416 * 512 * 1024 : ENNReal) by norm_num, mul_comm]
    have hfmMsg : failMass (decodeHMsgTarget targetFn) = ENNReal.ofReal fmMsgR := by
      rw [failMass_decodeHMsgTarget targetFn htf, fmMsgR,
        ENNReal.ofReal_div_of_pos (by unfold HMSG_DEN_174; positivity)]
      simp
    calc zSign * expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) step
        ≤ ENNReal.ofReal zrR * (failMass (decodeHMsgTarget targetFn) * (Ujt rejCnt : ENNReal) +
            ((HMSG_MULT : ENNReal) / 2 ^ 256) * ∑ gd : GoodDigest, gdBnd gd) :=
          mul_le_mul' zSign_le_zr hev
      _ ≤ ENNReal.ofReal zrR * (ENNReal.ofReal fmMsgR * ENNReal.ofReal (Ujt rejCnt : ℝ) +
            (ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / 416)) * ENNReal.ofReal (Ujt rejCnt : ℝ) +
             ENNReal.ofReal pAccR * A0 +
             ENNReal.ofReal (pAccR * ((rejCnt : ℝ) / (416 * 512 * 1024))) * A2)) := by
          refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
          · rw [hfmMsg, ENNReal.ofReal_natCast]
          · refine (mul_le_mul' le_rfl hsumGd).trans ?_
            rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hgdCard, ENNReal.ofReal_natCast]
            exact add_le_add (add_le_add (mul_le_mul' hskipReal le_rfl) le_rfl) (mul_le_mul' hdangReal le_rfl)
      _ = ENNReal.ofReal (zrR * (fmMsgR * (Ujt rejCnt : ℝ) + pAccR * (
            ((rejCnt : ℝ) / 416) * (Ujt rejCnt : ℝ) +
            zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)) +
            ((rejCnt : ℝ) / (416 * 512 * 1024)) * (zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)))))) := by
          dsimp only [A0, A2]
          have hA0nn : 0 ≤ zFr * (a0R + b0R * (Ujt (rejCnt + 1) : ℝ)) := by
            have := zFr_nonneg; have := a0R_nonneg; have := b0R_nonneg; positivity
          have hA2nn : 0 ≤ zFr * (a2R + b2R * (Ujt (rejCnt + 1) : ℝ)) := by
            have := zFr_nonneg; have := a2R_nonneg; have := b2R_nonneg; positivity
          rw [← ENNReal.ofReal_mul fmMsgR_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg pAccR_nonneg (by positivity)),
            ← ENNReal.ofReal_mul pAccR_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg pAccR_nonneg (by positivity)),
            ← ENNReal.ofReal_add (by have := pAccR_nonneg; positivity) (mul_nonneg pAccR_nonneg hA0nn),
            ← ENNReal.ofReal_add (by have := pAccR_nonneg; positivity) (by have := pAccR_nonneg; positivity),
            ← ENNReal.ofReal_add (by have := fmMsgR_nonneg; positivity) (by have := pAccR_nonneg; positivity),
            ← ENNReal.ofReal_mul zrR_nonneg]
          congr 1; ring
      _ ≤ ENNReal.ofReal (Ujt rejCnt : ℝ) := ENNReal.ofReal_le_ofReal (levelOK_real hrej20)
      _ = (Ujt rejCnt : ENNReal) := ENNReal.ofReal_natCast _

theorem V_signIdealWithFuel_le (fuel : Nat) (hf : fuel ≤ M_FTS) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealWithFuel fuel sk msg) ∅ ≤ (2 : ENNReal) ^ 16 := by
  unfold signIdealWithFuel
  let preM : OracleComp HashSpec (L3Heap × RVal) := do
    let (l3Heap, _) ← buildL3HeapM (skSeedOf sk) false
    let prfR ← hQuery (wirePrfMsg (skPrfOf sk) msg)
    pure (l3Heap, rOfAns prfR)
  have hpreOQ : OnlyQueries (fun q => queryTag q < 3) preM := by
    dsimp only [preM]
    refine onlyQueries_bind (onlyQueries_mono (fun q hq => by omega) (onlyQueries_buildL3HeapM _ _)) fun _ =>
      onlyQueries_bind ?_ fun _ => onlyQueries_pure _ _
    rw [onlyQueries_hQuery, queryTag_wirePrfMsg]; decide
  have hpreCB : ∀ h : Hash, compBlocks h preM ≤ 388894 + 1 := by
    intro h
    dsimp only [preM]
    rw [compBlocks_bind, compBlocks_buildL3HeapM_false, compBlocks_bind, compBlocks_hQuery,
      blocks_wirePrfMsg, compBlocks_pure, Nat.add_zero]
  have hrewrite :
      (do let skSeed := skSeedOf sk; let skPrf := skPrfOf sk
          let (l3Heap, _) ← buildL3HeapM skSeed false
          let prfR ← hQuery (wirePrfMsg skPrf msg)
          signTryLoopMemo skSeed msg l3Heap (rOfAns prfR) fuel 0 0 [] []) =
      (preM >>= fun p => signTryLoopMemo (skSeedOf sk) msg p.1 p.2 fuel 0 0 [] []) := by
    dsimp only [preM]
    conv_rhs => rw [bind_assoc]
    apply congrArg; funext x; rcases x with ⟨hp, _⟩
    dsimp only
    conv_rhs => rw [bind_assoc]
    apply congrArg; funext _; rw [pure_bind]
  rw [hrewrite]
  have hVpre : V zSign preM ∅ ≤ ENNReal.ofReal zL3r :=
    (V_of_compBlocks_le zSign one_le_zSign preM (388894 + 1) hpreCB ∅).trans zL3_le
  refine (V_bind_le zSign preM (fun p => signTryLoopMemo (skSeedOf sk) msg p.1 p.2 fuel 0 0 [] []) ∅
    (Ujt 0 : ENNReal) fun x hx => ?_).trans ?_
  · have hfr : ∀ q, queryTag q ≥ 3 → x.2 q = none := fun q hq =>
      roRun_preserves_fresh hpreOQ (fun h => by omega) ∅ rfl x hx
    have hinv0 : LoopInv x.1.2 msg 0 0 [] [] x.2 :=
      ⟨fun s _ _ => hfr _ (by rw [queryTag_wireHMsg]),
       fun _ _ q hq => hfr _ (by rw [queryTag_of_covL hq]; decide),
       fun _ _ q hq => hfr _ (by rw [queryTag_of_covL hq]; decide),
       ⟨[], le_rfl, fun _ _ _ _ _ q hq => hfr _ (by rw [queryTag_of_covL hq]; decide)⟩,
       le_rfl⟩
    exact V_signTryLoopMemo_le (skSeedOf sk) msg x.1.1 x.1.2 fuel 0 0 [] [] x.2 (by omega) (by decide) hinv0
  · refine (mul_le_mul' hVpre le_rfl).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul zL3r_nonneg]
    refine (ENNReal.ofReal_le_ofReal zL3_U0_le).trans ?_
    simp

/-- **SIGN compression moment bound:** `E_RO[2^(16 · N_sign / BUDGET_SIGN)] ≤ 2^16` for every `sk, msg`. -/
theorem V_signIdeal_le (sk : SecretKey) (msg : Message) :
    V zSign (signIdeal sk msg) ∅ ≤ (2 : ENNReal) ^ 16 :=
  V_signIdealWithFuel_le M_FTS le_rfl sk msg

end ShrincsGolfCandidate.M167_2832.Budgets
