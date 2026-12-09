import ShrincsGolfCandidate.M167_2832.Budgets
import ShrincsGolfCandidate.M167_2832.SecProjHBound
import ShrincsGolfCandidate.M167_2832.SecProjO2Main

/-!
# `M167_2832` extended `O5` closure (`SecO5Full.lean`, PIS-2 port)

`O5_m167_full`, moved out of `SecFinish.lean` (same namespace `ShrincsGolfCandidate.M167_2832.SecFinish`)
so that the PIS-2 closure file `Pis2Hop` can use it while `SecFinish` imports `Pis2Hop` for the final
assembly (`Machine/Refines` keeps importing `SecFinish`). The statement and proof are the base's (S 2818 row, with a right side
smaller by the factor `1 + 5 · 2^-24` for the weak tier,
`2^-133` slack, `θ = 2^-46 / 2^-101`) with `Q_MIN_M167 = 65741` (PIS-2 keygen, b16 row).
-/

namespace ShrincsGolfCandidate.M167_2832.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT)
open ShrincsGolfCandidate.M167_2832.OccSummary160 (MU_TOT_160 M2_B6_256)
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.PRTail (epsPR)
open ShrincsGolfCandidate.M167_2832.Budgets
  (M167Sizes m167Sub idealProgram OutputRefines CompRefines
   submission_completeness submission_compressionBudgets submission_verificationCompressionLimit)
open ShrincsGolfCandidate.M167_2832.TwoTier (perQ)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecProjH
open ShrincsGolfCandidate.M167_2832.SecProjO2
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (detGame ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail (exp_neg255_le)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1000
set_option autoImplicit false
attribute [local irreducible] M_WOTS sampleFullSecrets allDomain

/-! ### 1. Extended `O5` closure absorbing `BadHalfCasc` and 3× key-failure slack -/

/-- The good-key bill is at most `(1 + 5 · 2^-24)⁻¹ · Q / 2^127`; the margin pays for the weak tier. -/
theorem O5_m167_full {Q : Nat} (hQlo : Q_MIN_M167 ≤ Q) (hQhi : Q ≤ 2 ^ 127) :
    betaM167 Q +
      ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
       ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) ≤
      ENNReal.ofReal ((Q : ℝ) * perQ) := by
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by unfold Q_MIN_M167 at hQlo; omega)
  have hexp : ENNReal.ofReal (Real.exp (-255)) ≤ ENNReal.ofReal (((2 : ℝ) ^ 367)⁻¹) :=
    ENNReal.ofReal_le_ofReal (by simpa [one_div] using exp_neg255_le)
  set slackR : ℝ := ((2 : ℝ) ^ 367)⁻¹ + (3 * epsPR + ((2 : ℝ) ^ 367)⁻¹ + (1 / 2 : ℝ) ^ 145 + ((2 : ℝ) ^ 132)⁻¹)
  have hslack_nn : 0 ≤ slackR := by dsimp only [slackR]; unfold epsPR; positivity
  have hfix : ENNReal.ofReal (Real.exp (-255)) +
      ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
       ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) ≤
      ENNReal.ofReal slackR := by
    have h3 : (3 : ℝ≥0∞) * ENNReal.ofReal epsPR = ENNReal.ofReal (3 * epsPR) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hsum4 : (3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹) ≤
        ENNReal.ofReal (3 * epsPR + ((2 : ℝ) ^ 367)⁻¹ + (1 / 2 : ℝ) ^ 145 + ((2 : ℝ) ^ 132)⁻¹) := by
      rw [h3]
      refine (add_le_add (add_le_add (add_le_add le_rfl hexp) le_rfl) le_rfl).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by unfold epsPR; positivity) (by positivity),
          ← ENNReal.ofReal_add (by unfold epsPR; positivity) (by positivity),
          ← ENNReal.ofReal_add (by unfold epsPR; positivity) (by positivity)]
    refine (add_le_add hexp hsum4).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by unfold epsPR; positivity)]
  have hpowInv : ∀ n : Nat, ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := fun n => by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hrearr : betaM167 Q +
      ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
       ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹)) =
      (Q : ℝ≥0∞) * ENNReal.ofReal B_splitR +
      (thetaM167 Q * ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 94)⁻¹ + ((Q : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 94)⁻¹) ^ 2) +
        (thetaM167 Q)⁻¹ * ENNReal.ofReal m2R) +
      (ENNReal.ofReal (Real.exp (-255)) +
        ((3 : ℝ≥0∞) * ENNReal.ofReal epsPR + ENNReal.ofReal (Real.exp (-255)) +
         ENNReal.ofReal ((1 / 2 : ℝ) ^ 145) + ENNReal.ofReal (((2 : ℝ) ^ 132)⁻¹))) := by
    unfold betaM167; ring
  rw [hrearr]
  refine (add_le_add le_rfl hfix).trans ?_
  by_cases hQ94 : Q ≤ 2 ^ 94
  · have hth : thetaM167 Q = ENNReal.ofReal (((2 : ℝ) ^ 46)⁻¹) := by
      unfold thetaM167; rw [if_pos hQ94, hpowInv]
    have hthi : (thetaM167 Q)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ 46) := by
      unfold thetaM167; rw [if_pos hQ94, inv_inv, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hnnB : 0 ≤ (Q : ℝ) * B_splitR := mul_nonneg (Nat.cast_nonneg Q) B_splitR_nonneg
    have hnnM2 : 0 ≤ (2 : ℝ) ^ 46 * m2R := mul_nonneg (by positivity) m2R_nonneg
    have hnnTh : 0 ≤ ((2 : ℝ) ^ 46)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2) := by positivity
    rw [hthi, hth, hpowInv 94, ← ENNReal.ofReal_natCast Q,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hnnTh hnnM2,
      ← ENNReal.ofReal_add hnnB (add_nonneg hnnTh hnnM2),
      ← ENNReal.ofReal_add (add_nonneg hnnB (add_nonneg hnnTh hnnM2)) hslack_nn]
    apply ENNReal.ofReal_le_ofReal
    have hQloR : (65741 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQlo
    have hQ94R : (Q : ℝ) ≤ (2 : ℝ) ^ 94 := by exact_mod_cast hQ94
    have hsq : ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2 ≤ (Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ := by
      have hle1 : (Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hQ94R
      nlinarith [mul_nonneg hQposR.le (inv_nonneg.mpr (show (0 : ℝ) ≤ (2 : ℝ) ^ 94 by positivity))]
    have hcoef : B_splitR + ((2 : ℝ) ^ 46)⁻¹ * (2 * ((2 : ℝ) ^ 94)⁻¹) +
        ((2 : ℝ) ^ 46 * m2R + slackR) / 65741 ≤ perQ := by
      dsimp only [slackR]; unfold perQ
      unfold B_splitR cMaxR cNumM167 cDenM167 aAccR muLoR muHiR vOffR dPathR V_OFF_256 D_PATH_160 shiftR m2R epsPR
      unfold HT_INST BGS_N0 BGS_NM BGS_NL HMSG_MULT HMSG_K_MSG HMSG_Q_COMB
        HMSG_Q1 HMSG_Q2 HMSG_M1_BASE HMSG_POS_ODD HMSG_NM5 HMSG_T_MSG
        OccSummary160.MU_LO_160 OccSummary160.MU_HI_160 OccSummary160.M2_B6_256 UNIT
      push_cast; norm_num
    have hdiv : ((2 : ℝ) ^ 46 * m2R + slackR) ≤ (Q : ℝ) * (((2 : ℝ) ^ 46 * m2R + slackR) / 65741) := by
      have hnn : 0 ≤ (2 : ℝ) ^ 46 * m2R + slackR := add_nonneg hnnM2 hslack_nn
      rw [mul_div_assoc', le_div_iff₀ (by norm_num : (0 : ℝ) < 65741)]
      nlinarith
    have hstep1 : ((2 : ℝ) ^ 46)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2) ≤
        (Q : ℝ) * (((2 : ℝ) ^ 46)⁻¹ * (2 * ((2 : ℝ) ^ 94)⁻¹)) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ ((2 : ℝ) ^ 46)⁻¹ by positivity)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hcoef hQposR.le]
  · have hQ94gt : (2 : ℝ) ^ 94 ≤ (Q : ℝ) := by exact_mod_cast (show 2 ^ 94 ≤ Q by omega)
    have hQ127R : (Q : ℝ) ≤ (2 : ℝ) ^ 127 := by exact_mod_cast hQhi
    have hth : thetaM167 Q = ENNReal.ofReal (((2 : ℝ) ^ 101)⁻¹) := by
      unfold thetaM167; rw [if_neg hQ94, hpowInv]
    have hthi : (thetaM167 Q)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ 101) := by
      unfold thetaM167; rw [if_neg hQ94, inv_inv, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    have hnnB : 0 ≤ (Q : ℝ) * B_splitR := mul_nonneg (Nat.cast_nonneg Q) B_splitR_nonneg
    have hnnM2 : 0 ≤ (2 : ℝ) ^ 101 * m2R := mul_nonneg (by positivity) m2R_nonneg
    have hnnTh : 0 ≤ ((2 : ℝ) ^ 101)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2) := by positivity
    rw [hthi, hth, hpowInv 94, ← ENNReal.ofReal_natCast Q,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q),
      ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hnnTh hnnM2,
      ← ENNReal.ofReal_add hnnB (add_nonneg hnnTh hnnM2),
      ← ENNReal.ofReal_add (add_nonneg hnnB (add_nonneg hnnTh hnnM2)) hslack_nn]
    apply ENNReal.ofReal_le_ofReal
    have hsq : ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2 ≤ (Q : ℝ) * ((2 : ℝ) ^ 127 * ((2 : ℝ) ^ 94)⁻¹ ^ 2) := by
      have h1 : (Q : ℝ) * (Q : ℝ) ≤ (Q : ℝ) * (2 : ℝ) ^ 127 := mul_le_mul_of_nonneg_left hQ127R hQposR.le
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ ((2 : ℝ) ^ 94)⁻¹ ^ 2 by positivity)
      linarith
    have hcoef : B_splitR + ((2 : ℝ) ^ 101)⁻¹ * (((2 : ℝ) ^ 94)⁻¹ + (2 : ℝ) ^ 127 * ((2 : ℝ) ^ 94)⁻¹ ^ 2) +
        ((2 : ℝ) ^ 101 * m2R + slackR) / (2 : ℝ) ^ 94 ≤ perQ := by
      dsimp only [slackR]; unfold perQ
      unfold B_splitR cMaxR cNumM167 cDenM167 aAccR muLoR muHiR vOffR dPathR V_OFF_256 D_PATH_160 shiftR m2R epsPR
      unfold HT_INST BGS_N0 BGS_NM BGS_NL HMSG_MULT HMSG_K_MSG HMSG_Q_COMB
        HMSG_Q1 HMSG_Q2 HMSG_M1_BASE HMSG_POS_ODD HMSG_NM5 HMSG_T_MSG
        OccSummary160.MU_LO_160 OccSummary160.MU_HI_160 OccSummary160.M2_B6_256 UNIT
      push_cast; norm_num
    have hdiv : ((2 : ℝ) ^ 101 * m2R + slackR) ≤ (Q : ℝ) * (((2 : ℝ) ^ 101 * m2R + slackR) / (2 : ℝ) ^ 94) := by
      have hnn : 0 ≤ (2 : ℝ) ^ 101 * m2R + slackR := add_nonneg hnnM2 hslack_nn
      rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 94)]
      nlinarith
    have hstep1 : ((2 : ℝ) ^ 101)⁻¹ * ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹ + ((Q : ℝ) * ((2 : ℝ) ^ 94)⁻¹) ^ 2) ≤
        (Q : ℝ) * (((2 : ℝ) ^ 101)⁻¹ * (((2 : ℝ) ^ 94)⁻¹ + (2 : ℝ) ^ 127 * ((2 : ℝ) ^ 94)⁻¹ ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ ((2 : ℝ) ^ 101)⁻¹ by positivity)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hcoef hQposR.le]

/-! ### 2. Full Strong-Unforgeability Theorem (`ideal_secure_m167`) -/

end ShrincsGolfCandidate.M167_2832.SecFinish
