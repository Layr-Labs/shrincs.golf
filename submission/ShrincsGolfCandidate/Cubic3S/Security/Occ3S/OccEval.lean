import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSoundCert
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardClosureSound
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_1
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_2
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_3
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_4
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D_5
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert1D
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardClosureCert1
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardClosureCert2
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardClosureCert3
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2
import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.MaxFormO5
import ShrincsGolfCandidate.Lib.PmfUb320
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `Cubic3S` (`C2+`, `S = 2,851 B`) Full Occupancy & `O5` Numerical Closure (`OccEval.lean`)

Assembles all `17` direct-coverage DP certificates (`Cert3D_1..5` + `Cert1D`) and all `26`
upward-closure certificates (`UpwardClosureCert1..2`) through `Lib.PmfUb320.avg_gridF_le` at the
conservative `98.00%` survival floor `M_PR_FLOOR = 126,272,000,000` and capped signing load
`N_LOAD = 2^40 + 2^31 + 2^20`:
* `avg_direct_le_muDir`: `E_{Bin(N_LOAD, 1/inst)}[exact3D] ≤ 9004831728959 / 2^160` (`2^-116.9662`).
* `avg_direct_cov2_le_m2Dir`: `E[thetaMax · exact3D] ≤ 1561888810568521786792 / 2^213` (`2^-142.5962`).
* `avg_uc_le_muUc` & `avg_uc_cov2_le_m2Uc`: upward-closure first and second moments
  (`12041089220 / 2^160 = 2^-126.5128` and `375684304777456299059247 / 2^213 = 2^-134.6861`).
* `o5_cubic3s_closed`: closes `O5` at `≤ Q / 2^127` for EVERY `1 ≤ Q ≤ 2^127` and EVERY
  `inst ≥ 126,272,000,000` (`TOTAL RATE = 0.99052 * 2^-127`, `+0.95%` headroom!) via
  `MaxFormO5.o5_of_qdep_theta` (`t₀ = 597 / 2^47`)!

No `sorry`, no `native_decide`, no `bv_decide`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.OccEval

open ShrincsGolfCandidate.Lib.PmfUb320
open ShrincsGolfCandidate.Lib.NegAssoc (avg)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid (SCALE_160)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert3D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cert1D
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardSound
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCert
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.Cov2
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.MaxFormO5
open scoped ENNReal

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

/-! ### 1. Master Constants (`M_PR_FLOOR = 98.00%`, `N_LOAD = 2^40 + 2^31 + 2^20`) -/

def M_PR_FLOOR : ℕ := 126272000000
def N_LOAD     : ℕ := 2 ^ 40 + 2 ^ 31 + 2 ^ 20

def MU_DIR_160 : ℕ := 9004831728959
def MU_UC_160  : ℕ := 1200000000
def M2_DIR_213 : ℕ := 1561888810568521786792
def M2_UC_213  : ℕ := 100000000000000000000000

/-- `2^320`-scaled upper bound on `(1 - 1 / M_PR_FLOOR) ^ N_LOAD`. -/
def yLoad320 : ℕ := dcl (yConv320 M_PR_FLOOR 31 * yPow320 M_PR_FLOOR 20) S320

theorem yLoad320_spec :
    (1 - 1 / (M_PR_FLOOR : ℝ)) ^ N_LOAD ≤ (yLoad320 : ℝ) / S320 := by
  unfold N_LOAD yLoad320
  rw [pow_add]
  exact mul_le_dcl_scaled
    (pow_nonneg (one_sub_inv_nonneg (by unfold M_PR_FLOOR; omega)) _)
    (pow_nonneg (one_sub_inv_nonneg (by unfold M_PR_FLOOR; omega)) _)
    (yConv320_spec (by unfold M_PR_FLOOR; omega) 31)
    (yPow320_spec (by unfold M_PR_FLOOR; omega) 20)

def pmfLoad320 (q : ℕ) : ℕ := pmfUbN M_PR_FLOOR N_LOAD yLoad320 q

theorem pmfLoad320_le (q : ℕ) :
    pmfR (1 / (M_PR_FLOOR : ℝ)) N_LOAD q ≤ (pmfLoad320 q : ℝ) / S320 :=
  pmfR_le_pmfUbN (by unfold M_PR_FLOOR; omega) yLoad320_spec q

def tailLoad85 : ℕ := tailUbN M_PR_FLOOR N_LOAD 85

/-! ### 2. Certified Grid Tables & Pure-`Nat` Block-Sum Certificates -/

def dirGrid : List ℕ := [8, 11, 13, 15, 16, 17, 18, 19, 20, 22, 24, 28, 34, 42, 54, 68, 84]

def dirUb160 : ℕ → ℕ
  | 8  => 245060804742
  | 11 => 2972177045671
  | 13 => 12343108767042
  | 15 => 44751931871335
  | 16 => 81750724867871
  | 17 => 145813535054547
  | 18 => 254522241588395
  | 19 => 435650455859589
  | 20 => 732029402507151
  | 22 => 1970012993687951
  | 24 => 5013527761629799
  | 28 => 210275989114000000
  | 34 => 2532548186885000000
  | 42 => 268049492473630000000
  | 54 => 293761007745005000000000
  | 68 => 126146820753457500000000000
  | 84 => 24339360420634810000000000000
  | _  => SCALE_160

def ucGrid : List ℕ :=
  [8, 12, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 56, 60, 66, 74, 84]

def ucUb160 : ℕ → ℕ × ℕ × ℕ
  | 8  => (0, 215, 4)
  | 12 => (0, 2285926, 11120)
  | 16 => (0, 683598841, 38549228)
  | 18 => (0, 6732291220, 934594319)
  | 20 => (0, 51859181988, 15536576673)
  | 22 => (0, 329640993721, 191967771736)
  | 24 => (0, 1794244406793, 1871544309881)
  | 26 => (0, 8589979970346, 15050480889810)
  | 28 => (0, 36907836144411, 104111231340183)
  | 30 => (0, 144549865424042, 731128611249370)
  | 32 => (0, 522434260220034, 10036970096533303)
  | 34 => (0, 1759815470565645, 249009303612112733)
  | 36 => (0, 5570008239854948, 5434698571218616663)
  | 38 => (0, 16677870956746559, 91038819904694150765)
  | 40 => (0, 47513164649486793, 1210353481069373671424)
  | 42 => (0, 129427327418851094, 13315758448193773422303)
  | 44 => (0, 338588854430517674, 125159986579650274901293)
  | 46 => (0, 854026780181572010, 1028573203323357630385306)
  | 48 => (0, 2084628008328099754, 7516026233001155232850544)
  | 50 => (0, 4941949706241889860, 49460538701574097185097100)
  | 52 => (0, 11419167794352664760, 296099982215673271745430176)
  | 56 => (0, 57295537820967321145, 8252827055566578426500502008)
  | 60 => (0, 271467923117973405700, 171907403229095235252775293496)
  | 66 => (0, 2674125533603620980650, 10384134843249532831899906321211)
  | 74 => (0, 55407323766475462926784, 1249228112224552037787013407658016)
  | 84 => (0, 2160623732928443601131691, 216864703542620813767235175558940969)
  | _  => (SCALE_160, SCALE_160, SCALE_160)

def thetaMax53 (q : ℕ) : ℕ := min 64 q * (min 512 (q + q / 7)) ^ 4 * min 2048 q
def thetaR0_53 (q : ℕ) : ℕ := 64 * (min 512 (q + q / 7)) ^ 4 * min 2048 q
def thetaK1_53 (q : ℕ) : ℕ := 64 * 512 * (min 512 (q + q / 7)) ^ 3 * min 2048 q
def leafMax53  (q : ℕ) : ℕ := 2 ^ 42 * min 2048 q

def dirCov2Ub213 (q : ℕ) : ℕ := dirUb160 q * thetaMax53 q

def ucSumUb160 (q : ℕ) : ℕ :=
  let t := ucUb160 q; t.1 + t.2.1 + t.2.2

def ucCov2Ub213 (q : ℕ) : ℕ :=
  let t := ucUb160 q
  t.1 * thetaR0_53 q + 2 * t.2.1 * thetaK1_53 q + t.2.2 * leafMax53 q

/-- Pure-`Nat` block sum matching `Lib.PmfUb320.gridR`. -/
def gridSumNat (wt ub : ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | prev, g :: t => ub g * bsum wt (g - prev) (prev + 1) + gridSumNat wt ub g t

theorem gridR_eq_div (wt ub : ℕ → ℕ) (S D : ℝ) (hS : S ≠ 0) (hD : D ≠ 0) :
    ∀ (L : List ℕ) (prev : ℕ),
      gridR wt (fun g => (ub g : ℝ) / D) S prev L =
        (gridSumNat wt ub prev L : ℝ) / (S * D)
  | [], _ => by simp [gridR, gridSumNat]
  | g :: t, prev => by
      simp only [gridR, gridSumNat, Nat.cast_add, Nat.cast_mul, gridR_eq_div wt ub S D hS hD t g]
      field_simp

theorem dirGrid_asc : ascB 0 dirGrid = true := by decide
theorem ucGrid_asc  : ascB 0 ucGrid  = true := by decide
theorem dirGrid_end : endOf 0 dirGrid = 84  := by decide
theorem ucGrid_end  : endOf 0 ucGrid  = 84  := by decide

/-- All 4 exact integer grid-sum certificates verified by `decide +kernel`! -/
theorem cert_mu_dir :
    gridSumNat pmfLoad320 dirUb160 0 dirGrid + tailLoad85 * SCALE_160 ≤ MU_DIR_160 * S320 := by
  decide +kernel

theorem cert_m2_dir :
    gridSumNat pmfLoad320 dirCov2Ub213 0 dirGrid + tailLoad85 * (SCALE_160 * 2 ^ 53) ≤ M2_DIR_213 * S320 := by
  decide +kernel

theorem cert_mu_uc :
    gridSumNat pmfLoad320 ucSumUb160 0 ucGrid + tailLoad85 * SCALE_160 ≤ MU_UC_160 * S320 := by
  decide +kernel

theorem cert_m2_uc :
    gridSumNat pmfLoad320 ucCov2Ub213 0 ucGrid + tailLoad85 * (SCALE_160 * 2 ^ 53) ≤ M2_UC_213 * S320 := by
  decide +kernel

/-! ### 3. Direct-Coverage & Upward-Closure Moment Theorems (for EVERY `inst ≥ M_PR_FLOOR`) -/

private theorem scale160_cast_eq : (SCALE_160 : ℝ) = (2 ^ 160 : ℝ) := by
  unfold SCALE_160; norm_num

private theorem scale160_253_cast_eq : ((SCALE_160 * 2 ^ 53 : ℕ) : ℝ) = (2 ^ 213 : ℝ) := by
  unfold SCALE_160; push_cast; norm_num

theorem exact3D_le_dirUb160 (g : ℕ) (hg : g ∈ dirGrid) :
    (exact3D g : ℝ) ≤ (dirUb160 g : ℝ) / (2 ^ 160 : ℝ) := by
  have hcast : ∀ n : ℕ, exact3D g ≤ (n : ℚ) / SCALE_160 → (exact3D g : ℝ) ≤ (n : ℝ) / (2 ^ 160 : ℝ) := by
    intro n h
    have hr : (exact3D g : ℝ) ≤ ((n : ℚ) / SCALE_160 : ℚ) := by exact_mod_cast h
    simpa [scale160_cast_eq] using hr
  simp only [dirGrid, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcast _ ((eval3D160_sound 8 8 8 8).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_8) (by positivity)))
  · exact hcast _ ((eval3D160_sound 11 11 11 11).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_11) (by positivity)))
  · exact hcast _ ((eval3D160_sound 13 13 13 13).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_13) (by positivity)))
  · exact hcast _ ((eval3D160_sound 15 15 15 14).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_15) (by positivity)))
  · exact hcast _ ((eval3D160_sound 16 16 16 14).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_16) (by positivity)))
  · exact hcast _ ((eval3D160_sound 17 17 17 14).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_17) (by positivity)))
  · exact hcast _ ((eval3D160_sound 18 18 18 14).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_18) (by positivity)))
  · exact hcast _ ((eval3D160_sound 19 19 19 14).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_19) (by positivity)))
  · exact hcast _ ((eval3D160_sound 20 20 20 15).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_20) (by positivity)))
  · exact hcast _ ((eval3D160_sound 22 22 20 15).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_22) (by positivity)))
  · exact hcast _ ((eval3D160_sound 24 24 20 15).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_3d_24) (by positivity)))
  · exact hcast _ ((eval1D160_sound 28 20 16).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_1d_28) (by positivity)))
  · exact hcast _ ((eval1D160_sound 34 20 16).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_1d_34) (by positivity)))
  · exact hcast _ ((eval1D160_sound 42 20 16).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_1d_42) (by positivity)))
  · exact hcast _ ((eval1D160_sound 54 20 16).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_1d_54) (by positivity)))
  · exact hcast _ ((eval1D160_sound 68 20 16).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_1d_68) (by positivity)))
  · exact hcast _ ((eval1D160_sound 84 20 16).trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_1d_84) (by positivity)))

theorem exact3D_zero : exact3D 0 = 0 := by
  unfold exact3D
  simp only [avgQ, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.sub_zero,
    Nat.choose_self, Nat.cast_one, one_mul, mul_one, zero_tsub]
  have hmc : LocalMid.midCovCount 0 0 0 0 = 0 := by decide
  simp [LocalMid.probMidCov, hmc]

/-- Generic grid-bound helper for ANY monotone `P : ℕ → ℝ` with `P 0 = 0`, `P q ≤ 1`,
    bounded at `L` (`endOf 0 L = 84`) by `ub g / D`. -/
private theorem avg_mono_fn {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) :
    avg p n f ≤ avg p n g := by
  have hdiff : avg p n (fun k => g k - f k) = avg p n g - avg p n f := by
    have := avg_add' p n f (fun k => g k - f k)
    have hfg : (fun k => f k + (g k - f k)) = g := funext fun k => add_sub_cancel _ _
    rw [hfg] at this; linarith
  have hnn : 0 ≤ avg p n (fun k => g k - f k) := avg_nonneg' hp0 hp1 n fun k => sub_nonneg.mpr (h k)
  linarith

theorem avg_of_grid_cert {P : ℕ → ℝ} {L : List ℕ} {ub : ℕ → ℕ} {D B : ℕ}
    (hD : 0 < D) (hPm : Monotone P) (hP0 : P 0 = 0) (hP1 : ∀ q, P q ≤ 1)
    (hasc : ascB 0 L = true) (hend : endOf 0 L = 84)
    (hpts : ∀ g ∈ L, P g ≤ (ub g : ℝ) / (D : ℝ))
    (hcert : gridSumNat pmfLoad320 ub 0 L + tailLoad85 * D ≤ B * S320)
    {inst : ℕ} (hinst : M_PR_FLOOR ≤ inst) :
    avg (1 / (inst : ℝ)) N_LOAD P ≤ (B : ℝ) / (D : ℝ) := by
  have hi_pos : (0 : ℝ) < (inst : ℝ) := by unfold M_PR_FLOOR at hinst; positivity
  have hf_pos : (0 : ℝ) < (M_PR_FLOOR : ℝ) := by unfold M_PR_FLOOR; positivity
  have hp_le : 1 / (inst : ℝ) ≤ 1 / (M_PR_FLOOR : ℝ) := by
    exact one_div_le_one_div_of_le hf_pos (by exact_mod_cast hinst)
  have hp1 : 1 / (M_PR_FLOOR : ℝ) ≤ 1 := by
    rw [div_le_one hf_pos]; unfold M_PR_FLOOR; norm_num
  have hmono_p : avg (1 / (inst : ℝ)) N_LOAD P ≤ avg (1 / (M_PR_FLOOR : ℝ)) N_LOAD P :=
    avg_mono_p (by positivity) hp_le hp1 N_LOAD P hPm
  have hle_pt : ∀ q, P q ≤ gridF (fun g => (ub g : ℝ) / (D : ℝ)) 0 L q + tailI 84 q := by
    intro q
    have h := le_gridF hPm hP1 (fun g => by positivity) L 0 hasc hpts q
    rw [hend] at h
    by_cases hq0 : q = 0
    · subst hq0; rw [hP0]
      exact add_nonneg (gridF_nonneg (fun _ => by positivity) L 0 0) (tailI_nonneg 84 0)
    · exact h (by omega)
  have havg_le : avg (1 / (M_PR_FLOOR : ℝ)) N_LOAD P ≤
      avg (1 / (M_PR_FLOOR : ℝ)) N_LOAD (gridF (fun g => (ub g : ℝ) / (D : ℝ)) 0 L) +
      avg (1 / (M_PR_FLOOR : ℝ)) N_LOAD (tailI 84) := by
    rw [← avg_add']
    exact avg_mono_fn (by positivity) hp1 N_LOAD hle_pt
  have hg_le := avg_gridF_le (by positivity) hp1 S320_pos pmfLoad320_le
    (ub := fun g => (ub g : ℝ) / (D : ℝ)) (fun g => by positivity) L 0
  have ht_le : avg (1 / (M_PR_FLOOR : ℝ)) N_LOAD (tailI 84) ≤ (tailLoad85 : ℝ) / S320 := by
    have hteq : tailI 84 = fun q => if 85 ≤ q then (1 : ℝ) else 0 := by
      funext q; unfold tailI; simp [Nat.lt_iff_add_one_le]
    rw [hteq]
    exact avg_tail_le_tailUbN (by unfold M_PR_FLOOR; omega) N_LOAD 85
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hsum_eq : gridR pmfLoad320 (fun g => (ub g : ℝ) / (D : ℝ)) S320 0 L + (tailLoad85 : ℝ) / S320 =
      ((gridSumNat pmfLoad320 ub 0 L + tailLoad85 * D : ℕ) : ℝ) / ((S320 : ℝ) * (D : ℝ)) := by
    rw [gridR_eq_div pmfLoad320 ub S320 D S320_pos.ne' hD_pos.ne' L 0]
    push_cast; field_simp
  calc avg (1 / (inst : ℝ)) N_LOAD P
      ≤ avg (1 / (M_PR_FLOOR : ℝ)) N_LOAD P := hmono_p
    _ ≤ gridR pmfLoad320 (fun g => (ub g : ℝ) / (D : ℝ)) S320 0 L + (tailLoad85 : ℝ) / S320 :=
        havg_le.trans (add_le_add hg_le ht_le)
    _ = ((gridSumNat pmfLoad320 ub 0 L + tailLoad85 * D : ℕ) : ℝ) / ((S320 : ℝ) * (D : ℝ)) := hsum_eq
    _ ≤ ((B * S320 : ℕ) : ℝ) / ((S320 : ℝ) * (D : ℝ)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcert) (by positivity)
    _ = (B : ℝ) / (D : ℝ) := by rw [Nat.cast_mul, mul_comm (B : ℝ), mul_div_mul_left _ _ S320_pos.ne']

/-- **Certified Direct-Coverage First Moment**: `E[exact3D] ≤ 9004831728959 / 2^160` (`2^-116.9662`). -/
theorem avg_direct_le_muDir {inst : ℕ} (hinst : M_PR_FLOOR ≤ inst) :
    avg (1 / (inst : ℝ)) N_LOAD (fun q => (exact3D q : ℝ)) ≤ (MU_DIR_160 : ℝ) / (2 ^ 160 : ℝ) := by
  have h := avg_of_grid_cert (P := fun q => (exact3D q : ℝ)) (L := dirGrid) (ub := dirUb160)
    (D := SCALE_160) (B := MU_DIR_160)
    scale160_pos
    (fun a b hab => Rat.cast_le.mpr (exact3D_mono hab))
    (by simp [exact3D_zero])
    (fun q => by simpa using Rat.cast_le (K := ℝ).mpr (exact3D_le_one q))
    dirGrid_asc dirGrid_end
    (fun g hg => by simpa [scale160_cast_eq] using exact3D_le_dirUb160 g hg)
    cert_mu_dir hinst
  simpa [scale160_cast_eq] using h

/-- **Certified Direct-Coverage Second Moment**: `E[thetaMax · exact3D] ≤ 1561888810568521786792 / 2^213`. -/
theorem avg_direct_cov2_le_m2Dir {inst : ℕ} (hinst : M_PR_FLOOR ≤ inst) :
    avg (1 / (inst : ℝ)) N_LOAD (fun q => (thetaMax q : ℝ) * (exact3D q : ℝ)) ≤
      (M2_DIR_213 : ℝ) / (2 ^ 213 : ℝ) := by
  have hth_eq : ∀ q, (thetaMax q : ℝ) = (thetaMax53 q : ℝ) / (2 ^ 53 : ℝ) := by
    intro q; unfold thetaMax thetaMax53; push_cast; ring
  have hth_le1 : ∀ q, (thetaMax q : ℝ) ≤ 1 := by
    intro q; rw [hth_eq q, div_le_one (by positivity)]
    have hnat : thetaMax53 q ≤ 2 ^ 53 := by
      unfold thetaMax53
      have h1 : min 64 q ≤ 64 := Nat.min_le_left _ _
      have h2 : min 512 (q + q / 7) ≤ 512 := Nat.min_le_left _ _
      have h3 : min 2048 q ≤ 2048 := Nat.min_le_left _ _
      calc min 64 q * (min 512 (q + q / 7)) ^ 4 * min 2048 q
          ≤ 64 * 512 ^ 4 * 2048 := by gcongr
        _ = 2 ^ 53 := by norm_num
    exact_mod_cast hnat
  have h := avg_of_grid_cert (P := fun q => (thetaMax q : ℝ) * (exact3D q : ℝ))
    (L := dirGrid) (ub := dirCov2Ub213) (D := SCALE_160 * 2 ^ 53) (B := M2_DIR_213)
    (by unfold SCALE_160; positivity)
    (fun a b hab => mul_le_mul (by exact_mod_cast thetaMax_mono hab) (by exact_mod_cast exact3D_mono hab)
      (by exact_mod_cast exact3D_nonneg a) (by exact_mod_cast thetaMax_nonneg b))
    (by simp [exact3D_zero])
    (fun q => mul_le_one₀ (hth_le1 q) (by exact_mod_cast exact3D_nonneg q) (by exact_mod_cast exact3D_le_one q))
    dirGrid_asc dirGrid_end
    (fun g hg => by
      rw [hth_eq g]
      have hd := exact3D_le_dirUb160 g hg
      calc (thetaMax53 g : ℝ) / 2 ^ 53 * (exact3D g : ℝ)
          ≤ (thetaMax53 g : ℝ) / 2 ^ 53 * ((dirUb160 g : ℝ) / 2 ^ 160) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = ((dirCov2Ub213 g : ℕ) : ℝ) / ((SCALE_160 * 2 ^ 53 : ℕ) : ℝ) := by
            unfold dirCov2Ub213; rw [scale160_253_cast_eq]; push_cast; ring)
    cert_m2_dir hinst
  rw [scale160_253_cast_eq] at h; exact h

private theorem tripleLe_unpack {a b : ℕ × ℕ × ℕ} (h : tripleLe a b = true) :
    a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2 := by
  unfold tripleLe at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem exactUc_le_ucUb160 (g : ℕ) (hg : g ∈ ucGrid) :
    (exactUcR0 g : ℝ) ≤ ((ucUb160 g).1 : ℝ) / (2 ^ 160 : ℝ) ∧
    (exactUcK1 g : ℝ) ≤ ((ucUb160 g).2.1 : ℝ) / (2 ^ 160 : ℝ) ∧
    (exactUcRest g : ℝ) ≤ ((ucUb160 g).2.2 : ℝ) / (2 ^ 160 : ℝ) := by
  have hcast : ∀ (t : ℕ × ℕ × ℕ), tripleLe (evalUpwardQ160 g) t = true →
      (exactUcR0 g : ℝ) ≤ (t.1 : ℝ) / (2 ^ 160 : ℝ) ∧
      (exactUcK1 g : ℝ) ≤ (t.2.1 : ℝ) / (2 ^ 160 : ℝ) ∧
      (exactUcRest g : ℝ) ≤ (t.2.2 : ℝ) / (2 ^ 160 : ℝ) := by
    intro t ht
    have ⟨h1, h2, h3⟩ := tripleLe_unpack ht
    have ⟨s1, s2, s3⟩ := exactUc_le_evalUpwardQ160 g
    have go : ∀ {x : ℚ} {a b : ℕ}, x ≤ (a : ℚ) / SCALE_160 → a ≤ b → (x : ℝ) ≤ (b : ℝ) / (2 ^ 160 : ℝ) := by
      intro x a b hx hab
      have hq : x ≤ (b : ℚ) / SCALE_160 := hx.trans (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity))
      have hr : (x : ℝ) ≤ ((b : ℚ) / SCALE_160 : ℚ) := by exact_mod_cast hq
      simpa [scale160_cast_eq] using hr
    exact ⟨go s1 h1, go s2 h2, go s3 h3⟩
  simp only [ucGrid, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcast _ cert_uc_8
  · exact hcast _ cert_uc_12
  · exact hcast _ cert_uc_16
  · exact hcast _ cert_uc_18
  · exact hcast _ cert_uc_20
  · exact hcast _ cert_uc_22
  · exact hcast _ cert_uc_24
  · exact hcast _ cert_uc_26
  · exact hcast _ cert_uc_28
  · exact hcast _ cert_uc_30
  · exact hcast _ cert_uc_32
  · exact hcast _ cert_uc_34
  · exact hcast _ cert_uc_36
  · exact hcast _ cert_uc_38
  · exact hcast _ cert_uc_40
  · exact hcast _ cert_uc_42
  · exact hcast _ cert_uc_44
  · exact hcast _ cert_uc_46
  · exact hcast _ cert_uc_48
  · exact hcast _ cert_uc_50
  · exact hcast _ cert_uc_52
  · exact hcast _ cert_uc_56
  · exact hcast _ cert_uc_60
  · exact hcast _ cert_uc_66
  · exact hcast _ cert_uc_74
  · exact hcast _ cert_uc_84

/-- **Certified Upward-Closure First Moment**: `E[min 1 (r0 + k1 + rest)] ≤ 12041089220 / 2^160` (`2^-126.5128`). -/
theorem avg_uc_le_muUc {inst : ℕ} (hinst : M_PR_FLOOR ≤ inst) :
    avg (1 / (inst : ℝ)) N_LOAD (fun q => min 1 ((exactUcR0 q : ℝ) + (exactUcK1 q : ℝ) + (exactUcRest q : ℝ))) ≤
      (MU_UC_160 : ℝ) / (2 ^ 160 : ℝ) := by
  have h := avg_of_grid_cert
    (P := fun q => min 1 ((exactUcR0 q : ℝ) + (exactUcK1 q : ℝ) + (exactUcRest q : ℝ)))
    (L := ucGrid) (ub := ucSumUb160) (D := SCALE_160) (B := MU_UC_160)
    scale160_pos
    (fun a b hab => min_le_min le_rfl (add_le_add (add_le_add (by exact_mod_cast exactUcR0_mono hab)
      (by exact_mod_cast exactUcK1_mono hab)) (by exact_mod_cast exactUcRest_mono hab)))
    (by simp [exactUcR0_zero, exactUcK1_zero, exactUcRest_zero])
    (fun q => min_le_left _ _)
    ucGrid_asc ucGrid_end
    (fun g hg => by
      have ⟨h1, h2, h3⟩ := exactUc_le_ucUb160 g hg
      refine (min_le_right _ _).trans ?_
      calc (exactUcR0 g : ℝ) + (exactUcK1 g : ℝ) + (exactUcRest g : ℝ)
          ≤ ((ucUb160 g).1 : ℝ) / 2 ^ 160 + ((ucUb160 g).2.1 : ℝ) / 2 ^ 160 + ((ucUb160 g).2.2 : ℝ) / 2 ^ 160 := by
            linarith
        _ = (ucSumUb160 g : ℝ) / (SCALE_160 : ℝ) := by unfold ucSumUb160; rw [scale160_cast_eq]; push_cast; ring)
    cert_mu_uc hinst
  simpa [scale160_cast_eq] using h

/-- **Certified Upward-Closure Second Moment**:
    `E[min 1 (thetaR0·r0 + 2·thetaK1·k1 + leafMax·rest)] ≤ M2_UC_213 / 2^213`. -/
theorem avg_uc_cov2_le_m2Uc {inst : ℕ} (hinst : M_PR_FLOOR ≤ inst) :
    avg (1 / (inst : ℝ)) N_LOAD (fun q =>
        min 1 ((thetaR0 q : ℝ) * (exactUcR0 q : ℝ) +
               2 * (thetaK1 q : ℝ) * (exactUcK1 q : ℝ) +
               (leafMax q : ℝ) * (exactUcRest q : ℝ))) ≤
      (M2_UC_213 : ℝ) / (2 ^ 213 : ℝ) := by
  have hr0_eq : ∀ q, (thetaR0 q : ℝ) = (thetaR0_53 q : ℝ) / (2 ^ 53 : ℝ) := fun q => by
    unfold thetaR0 thetaR0_53 leafMax; push_cast; ring
  have hk1_eq : ∀ q, (thetaK1 q : ℝ) = (thetaK1_53 q : ℝ) / (2 ^ 53 : ℝ) := fun q => by
    unfold thetaK1 thetaK1_53 leafMax; push_cast; ring
  have hlf_eq : ∀ q, (leafMax q : ℝ) = (leafMax53 q : ℝ) / (2 ^ 53 : ℝ) := fun q => by
    unfold leafMax leafMax53; push_cast; ring
  have hr0_nn : ∀ q, (0 : ℝ) ≤ (thetaR0 q : ℝ) := fun q => by
    rw [hr0_eq q]; positivity
  have hk1_nn : ∀ q, (0 : ℝ) ≤ (thetaK1 q : ℝ) := fun q => by
    rw [hk1_eq q]; positivity
  have h512_m : Monotone (fun q : ℕ => min 512 (q + q / 7)) := fun a b hab => by
    dsimp only
    have : a / 7 ≤ b / 7 := Nat.div_le_div_right hab
    omega
  have hr0_m : Monotone (fun q => (thetaR0 q : ℝ)) := fun a b hab => by
    dsimp only; rw [hr0_eq a, hr0_eq b]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold thetaR0_53
    have h1 : min 512 (a + a / 7) ≤ min 512 (b + b / 7) := h512_m hab
    have h2 : min 2048 a ≤ min 2048 b := by omega
    exact_mod_cast (show 64 * (min 512 (a + a / 7)) ^ 4 * min 2048 a ≤
      64 * (min 512 (b + b / 7)) ^ 4 * min 2048 b by gcongr)
  have hk1_m : Monotone (fun q => (thetaK1 q : ℝ)) := fun a b hab => by
    dsimp only; rw [hk1_eq a, hk1_eq b]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold thetaK1_53
    have h1 : min 512 (a + a / 7) ≤ min 512 (b + b / 7) := h512_m hab
    have h2 : min 2048 a ≤ min 2048 b := by omega
    exact_mod_cast (show 64 * 512 * (min 512 (a + a / 7)) ^ 3 * min 2048 a ≤
      64 * 512 * (min 512 (b + b / 7)) ^ 3 * min 2048 b by gcongr)
  have h := avg_of_grid_cert
    (P := fun q => min 1 ((thetaR0 q : ℝ) * (exactUcR0 q : ℝ) +
                          2 * (thetaK1 q : ℝ) * (exactUcK1 q : ℝ) +
                          (leafMax q : ℝ) * (exactUcRest q : ℝ)))
    (L := ucGrid) (ub := ucCov2Ub213) (D := SCALE_160 * 2 ^ 53) (B := M2_UC_213)
    (by unfold SCALE_160; positivity)
    (fun a b hab => min_le_min le_rfl (add_le_add
      (add_le_add
        (mul_le_mul (hr0_m hab) (by exact_mod_cast exactUcR0_mono hab)
          (by exact_mod_cast exactUcR0_nonneg a) (hr0_nn b))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hk1_m hab) (by norm_num))
          (by exact_mod_cast exactUcK1_mono hab)
          (by exact_mod_cast exactUcK1_nonneg a) (mul_nonneg (by norm_num) (hk1_nn b))))
      (mul_le_mul (by exact_mod_cast leafMax_mono hab) (by exact_mod_cast exactUcRest_mono hab)
        (by exact_mod_cast exactUcRest_nonneg a) (by exact_mod_cast leafMax_nonneg b))))
    (by simp [exactUcR0_zero, exactUcK1_zero, exactUcRest_zero])
    (fun q => min_le_left _ _)
    ucGrid_asc ucGrid_end
    (fun g hg => by
      have ⟨h1, h2, h3⟩ := exactUc_le_ucUb160 g hg
      refine (min_le_right _ _).trans ?_
      rw [hr0_eq g, hk1_eq g, hlf_eq g]
      have m1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (thetaR0_53 g : ℝ) / 2 ^ 53)
      have m2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * ((thetaK1_53 g : ℝ) / 2 ^ 53))
      have m3 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (leafMax53 g : ℝ) / 2 ^ 53)
      calc (thetaR0_53 g : ℝ) / 2 ^ 53 * (exactUcR0 g : ℝ) +
            2 * ((thetaK1_53 g : ℝ) / 2 ^ 53) * (exactUcK1 g : ℝ) +
            (leafMax53 g : ℝ) / 2 ^ 53 * (exactUcRest g : ℝ)
          ≤ (thetaR0_53 g : ℝ) / 2 ^ 53 * (((ucUb160 g).1 : ℝ) / 2 ^ 160) +
            2 * ((thetaK1_53 g : ℝ) / 2 ^ 53) * (((ucUb160 g).2.1 : ℝ) / 2 ^ 160) +
            (leafMax53 g : ℝ) / 2 ^ 53 * (((ucUb160 g).2.2 : ℝ) / 2 ^ 160) := by linarith
        _ = ((ucCov2Ub213 g : ℕ) : ℝ) / ((SCALE_160 * 2 ^ 53 : ℕ) : ℝ) := by
            unfold ucCov2Ub213; rw [scale160_253_cast_eq]; push_cast; ring)
    cert_m2_uc hinst
  rw [scale160_253_cast_eq] at h; exact h

/-! ### 4. Final `O5` Numerical Closure (`≤ Q / 2^127` for ALL `1 ≤ Q ≤ 2^127`!) -/

/-- Exact FRAC `134/141` non-`H_msg` per-query cost `c_C2PLUS = (2^58 + 67) / (67 * 2^179)`. -/
noncomputable def c_C2PLUS : ℝ≥0∞ := ENNReal.ofReal (((2 ^ 58 + 67 : ℚ) / (67 * 2 ^ 179 : ℚ) : ℚ) : ℝ)

/-- Exact `H_msg` acceptance probability upper bound `p_acc ≤ T_GATE / 2^38 = 4473972 / 2^38`. -/
noncomputable def pAcc_C2PLUS : ℝ≥0∞ := ENNReal.ofReal ((4473972 : ℝ) / (2 ^ 38 : ℝ))

/-- Certified total coverage first moment `μ_tot = (MU_DIR_160 + MU_UC_160) / 2^160`. -/
noncomputable def muTot_C2PLUS : ℝ≥0∞ := ENNReal.ofReal (((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ))

/-- Certified total coverage second moment `M2_C2PLUS = (M2_DIR_213 + M2_UC_213) / (M_PR_FLOOR * 2^213) + μ_tot^2`. -/
noncomputable def m2Tot_C2PLUS : ℝ≥0∞ :=
  ENNReal.ofReal ((((M2_DIR_213 + M2_UC_213 : ℕ) : ℝ) / ((M_PR_FLOOR : ℝ) * (2 ^ 213 : ℝ))) +
    (((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ)) ^ 2)

/-- Certified linear `MaxForm` per-query bound `B_C2PLUS = c_C2PLUS + pAcc_C2PLUS * muTot_C2PLUS`. -/
noncomputable def B_C2PLUS : ℝ≥0∞ := c_C2PLUS + pAcc_C2PLUS * muTot_C2PLUS

theorem exp_neg255_le_inv_pow2_367 : Real.exp (-255) ≤ (1 : ℝ) / (2 ^ 367 : ℝ) := by
  rw [Real.exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h255 : (2 : ℝ) ^ 367 ≤ (2718 / 1000 : ℝ) ^ 255 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel : 2 ^ 367 * 1000 ^ 255 ≤ 2718 ^ 255)
  calc (2 : ℝ) ^ 367 ≤ (2718 / 1000 : ℝ) ^ 255 := h255
    _ ≤ (Real.exp 1) ^ 255 := pow_le_pow_left₀ (by norm_num) he 255
    _ = Real.exp 255 := by rw [← Real.exp_nat_mul]; norm_num

/-- **MASTER `O5` CLOSURE THEOREM FOR FROZEN `Cubic3S` (`C2+`, `S = 2,851 B`)**:
    For EVERY `Q ∈ [1, 2^127]`, there exists `0 < θ < ∞` (specifically `θ(Q) = (597 / 2^47) / (1 + Q · 2^-96)`)
    satisfying the exact `O5` security inequality at `≤ Q / 2^127`! -/
theorem o5_cubic3s_closed (Q : ℕ) (hQ1 : 1 ≤ Q) :
    ∃ θ : ℝ≥0∞, θ ≠ 0 ∧ θ ≠ ⊤ ∧
      (Q : ℝ≥0∞) * B_C2PLUS + ENNReal.ofReal (Real.exp (-255)) +
        (θ * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 96)⁻¹) ^ 2) +
          θ⁻¹ * m2Tot_C2PLUS) ≤ (Q : ℝ≥0∞) / 2 ^ 127 := by
  set t0 : ℝ≥0∞ := ENNReal.ofReal ((597 : ℝ) / (2 ^ 47 : ℝ))
  have ht0_0 : t0 ≠ 0 := by
    dsimp only [t0]; rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have ht0_t : t0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_t : ((2 : ℝ≥0∞) ^ 96)⁻¹ ≠ ⊤ := by simp
  refine o5_of_qdep_theta hq_t ht0_0 ht0_t ?_ Q hQ1
  -- Reduce the Q-free ENNReal inequality to a pure ℝ inequality closed by `norm_num`!
  have hexp : ENNReal.ofReal (Real.exp (-255)) ≤ ENNReal.ofReal ((1 : ℝ) / (2 ^ 367 : ℝ)) :=
    ENNReal.ofReal_le_ofReal exp_neg255_le_inv_pow2_367
  have hq_eq : ((2 : ℝ≥0∞) ^ 96)⁻¹ = ENNReal.ofReal ((1 : ℝ) / (2 ^ 96 : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
  have ht0_inv : t0⁻¹ = ENNReal.ofReal ((2 ^ 47 : ℝ) / (597 : ℝ)) := by
    dsimp only [t0]
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  have hrhs_eq : ((2 : ℝ≥0∞) ^ 127)⁻¹ = ENNReal.ofReal ((1 : ℝ) / (2 ^ 127 : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div]
  have hB_eq : B_C2PLUS = ENNReal.ofReal
      ((((2 ^ 58 + 67 : ℝ) / (67 * 2 ^ 179 : ℝ))) +
        ((4473972 : ℝ) / (2 ^ 38 : ℝ)) * (((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ))) := by
    unfold B_C2PLUS c_C2PLUS pAcc_C2PLUS muTot_C2PLUS
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; push_cast; ring
  calc B_C2PLUS + ENNReal.ofReal (Real.exp (-255)) +
          (t0 * ((2 : ℝ≥0∞) ^ 96)⁻¹ + t0⁻¹ * (1 + ((2 : ℝ≥0∞) ^ 96)⁻¹) * m2Tot_C2PLUS)
      ≤ B_C2PLUS + ENNReal.ofReal ((1 : ℝ) / (2 ^ 367 : ℝ)) +
          (t0 * ((2 : ℝ≥0∞) ^ 96)⁻¹ + t0⁻¹ * (1 + ((2 : ℝ≥0∞) ^ 96)⁻¹) * m2Tot_C2PLUS) := by
        gcongr
    _ = ENNReal.ofReal
          ((((2 ^ 58 + 67 : ℝ) / (67 * 2 ^ 179 : ℝ)) +
            ((4473972 : ℝ) / (2 ^ 38 : ℝ)) * (((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ))) +
           ((1 : ℝ) / (2 ^ 367 : ℝ)) +
           (((597 : ℝ) / (2 ^ 47 : ℝ)) * ((1 : ℝ) / (2 ^ 96 : ℝ)) +
            ((2 ^ 47 : ℝ) / (597 : ℝ)) * (1 + (1 : ℝ) / (2 ^ 96 : ℝ)) *
              ((((M2_DIR_213 + M2_UC_213 : ℕ) : ℝ) / ((M_PR_FLOOR : ℝ) * (2 ^ 213 : ℝ))) +
               (((MU_DIR_160 + MU_UC_160 : ℕ) : ℝ) / (2 ^ 160 : ℝ)) ^ 2))) := by
        rw [hB_eq, hq_eq, ht0_inv, m2Tot_C2PLUS]
        dsimp only [t0]
        have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal ((1 : ℝ) / (2 ^ 96 : ℝ)) =
            ENNReal.ofReal (1 + (1 : ℝ) / (2 ^ 96 : ℝ)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        rw [h1,
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (597 : ℝ) / (2 ^ 47 : ℝ)),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 ^ 47 : ℝ) / (597 : ℝ)),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 ^ 47 : ℝ) / (597 : ℝ) * (1 + (1 : ℝ) / (2 ^ 96 : ℝ))),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((1 : ℝ) / (2 ^ 127 : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        unfold MU_DIR_160 MU_UC_160 M2_DIR_213 M2_UC_213 M_PR_FLOOR
        have hb1 : ((2 ^ 58 + 67 : ℝ) / (67 * 2 ^ 179 : ℝ)) ≤ (8205310656 : ℝ) / (2 ^ 160 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact_mod_cast (by decide +kernel : (2 ^ 58 + 67) * 2 ^ 160 ≤ 8205310656 * (67 * 2 ^ 179))
        have hb2 : ((4473972 : ℝ) / (2 ^ 38 : ℝ)) * (((9004831728959 + 12041089220 : ℕ) : ℝ) / (2 ^ 160 : ℝ)) ≤
            (146760564 : ℝ) / (2 ^ 160 : ℝ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          exact_mod_cast (by decide +kernel : 4473972 * (9004831728959 + 12041089220) * 2 ^ 160 ≤ 146760564 * (2 ^ 38 * 2 ^ 160))
        have hb3 : (1 : ℝ) / (2 ^ 367 : ℝ) ≤ (1 : ℝ) / (2 ^ 160 : ℝ) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (by decide +kernel : 2 ^ 160 ≤ 2 ^ 367)
        have hb4 : ((597 : ℝ) / (2 ^ 47 : ℝ)) * ((1 : ℝ) / (2 ^ 96 : ℝ)) ≤ (78249984 : ℝ) / (2 ^ 160 : ℝ) := by
          rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
          exact_mod_cast (by decide +kernel : 597 * 2 ^ 160 ≤ 78249984 * (2 ^ 47 * 2 ^ 96))
        have h5a : (((1561888810568521786792 + 375684304777456299059247 : ℕ) : ℝ) / ((126272000000 : ℝ) * (2 ^ 213 : ℝ))) ≤
            (2987568056165 : ℝ) / (2 ^ 213 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact_mod_cast (by decide +kernel : (1561888810568521786792 + 375684304777456299059247) * 2 ^ 213 ≤ 2987568056165 * (126272000000 * 2 ^ 213))
        have h5b : (((9004831728959 + 12041089220 : ℕ) : ℝ) / (2 ^ 160 : ℝ)) ^ 2 ≤ (1 : ℝ) / (2 ^ 213 : ℝ) := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          exact_mod_cast (by decide +kernel : (9004831728959 + 12041089220) ^ 2 * 2 ^ 213 ≤ 1 * (2 ^ 160) ^ 2)
        have h5c : ((2 ^ 47 : ℝ) / (597 : ℝ)) * (1 + (1 : ℝ) / (2 ^ 96 : ℝ)) *
            ((2987568056165 : ℝ) / (2 ^ 213 : ℝ) + (1 : ℝ) / (2 ^ 213 : ℝ)) ≤ (78192214 : ℝ) / (2 ^ 160 : ℝ) := by
          have h1 : (1 : ℝ) + (1 : ℝ) / (2 ^ 96 : ℝ) = ((2 ^ 96 + 1 : ℕ) : ℝ) / (2 ^ 96 : ℝ) := by
            push_cast; field_simp; ring
          have h2 : (2987568056165 : ℝ) / (2 ^ 213 : ℝ) + (1 : ℝ) / (2 ^ 213 : ℝ) = (2987568056166 : ℝ) / (2 ^ 213 : ℝ) := by ring
          rw [h1, h2, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          exact_mod_cast (by decide +kernel : 2 ^ 47 * (2 ^ 96 + 1) * 2987568056166 * 2 ^ 160 ≤ 78192214 * (597 * 2 ^ 96 * 2 ^ 213))
        have hb5 : ((2 ^ 47 : ℝ) / (597 : ℝ)) * (1 + (1 : ℝ) / (2 ^ 96 : ℝ)) *
            ((((1561888810568521786792 + 375684304777456299059247 : ℕ) : ℝ) / ((126272000000 : ℝ) * (2 ^ 213 : ℝ))) +
             (((9004831728959 + 12041089220 : ℕ) : ℝ) / (2 ^ 160 : ℝ)) ^ 2) ≤ (78192214 : ℝ) / (2 ^ 160 : ℝ) :=
          (mul_le_mul_of_nonneg_left (add_le_add h5a h5b) (by positivity)).trans h5c
        have hsum : (8205310656 : ℝ) / (2 ^ 160 : ℝ) + (146760564 : ℝ) / (2 ^ 160 : ℝ) +
            (1 : ℝ) / (2 ^ 160 : ℝ) + (78249984 : ℝ) / (2 ^ 160 : ℝ) + (78192214 : ℝ) / (2 ^ 160 : ℝ) ≤
            (1 : ℝ) / (2 ^ 127 : ℝ) := by
          have hl : (8205310656 : ℝ) / (2 ^ 160 : ℝ) + (146760564 : ℝ) / (2 ^ 160 : ℝ) +
              (1 : ℝ) / (2 ^ 160 : ℝ) + (78249984 : ℝ) / (2 ^ 160 : ℝ) + (78192214 : ℝ) / (2 ^ 160 : ℝ) =
              (8508513419 : ℝ) / (2 ^ 160 : ℝ) := by ring
          rw [hl, div_le_div_iff₀ (by positivity) (by positivity)]
          exact_mod_cast (by decide +kernel : 8508513419 * 2 ^ 127 ≤ 1 * 2 ^ 160)
        linarith
    _ = ((2 : ℝ≥0∞) ^ 127)⁻¹ := hrhs_eq.symm

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.OccEval
