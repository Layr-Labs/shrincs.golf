import ShrincsGolfCandidate.M167_2832.PairDPLocalCert
import ShrincsGolfCandidate.M167_2832.PairDPLocalABCert
import ShrincsGolfCandidate.M167_2832.PairDPBridge
import ShrincsGolfCandidate.M167_2832.PairDPReplay0
import ShrincsGolfCandidate.M167_2832.PairDPReplay1
import ShrincsGolfCandidate.M167_2832.PairDPReplay2
import ShrincsGolfCandidate.M167_2832.PairDPReplay3
import ShrincsGolfCandidate.M167_2832.PairDPReplay4
import ShrincsGolfCandidate.M167_2832.PairDPReplay5
import ShrincsGolfCandidate.M167_2832.PairDPReplay6
import ShrincsGolfCandidate.M167_2832.MaxFormClosure

/-!
# `M167_2832` (`S = 2,823 B`) Certified 3-State PairDP Summary (`PairDPSummary.lean`)

Combines:
1. Certified 1-target, 2-target, and 14-leaf `k2AB` `2^256` local bounds (`PairDPLocalCert`, `PairDPLocalABCert`)
2. 3-State 2D PairDP backward-induction soundness bridge (`PairDPBridge`)
3. Kernel-verified replay values for `q = 1..19` (`PairDPReplay0..6`)
4. Exact `pLoad` binomial PMF upper bounds (`OccSummary160`) and clean-head second-moment bridge
   (`MaxFormClosure.pairLoHyp_of_pairCoverDirect`)

to prove the final clean-head second-moment contract:
`pairLoHyp_m167 : MaxFormClosure.PairLoHyp MaxFormClosure.m2LoCapR`.
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPSummary

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT)
open ShrincsGolfCandidate.M167_2832.OccFirewall (ForgeDirectFrom umean)
open ShrincsGolfCandidate.M167_2832.OccSummary160
  (Q_SPLIT MU_LO_160 pLoad binomPmfR binomPmfR_le_pLoad)
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel (pairDPVal)
open ShrincsGolfCandidate.M167_2832.PairDPLocalCert
open ShrincsGolfCandidate.M167_2832.PairDPLocalABCert
  (guardlessLocal2ABBound256W0 guardlessLocal2ABBound256WM)
open ShrincsGolfCandidate.M167_2832.PairDPBridge
open ShrincsGolfCandidate.M167_2832.PairDPReplay0
open ShrincsGolfCandidate.M167_2832.PairDPReplay1
open ShrincsGolfCandidate.M167_2832.PairDPReplay2
open ShrincsGolfCandidate.M167_2832.PairDPReplay3
open ShrincsGolfCandidate.M167_2832.PairDPReplay4
open ShrincsGolfCandidate.M167_2832.PairDPReplay5
open ShrincsGolfCandidate.M167_2832.PairDPReplay6
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
  (PairLoHyp m2LoCapR M2_LO_CAP_256 pairLoHyp_of_pairCoverDirect)
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ### 1. Certified `q = 1..19` PairDP Lookup Table -/

/-- Exact kernel-verified `2^256`-scaled 3-State PairDP upper bounds for `q = 1..19`. -/
def pairTbl : Nat → Nat
  | 1  => 1
  | 2  => 529344072557568
  | 3  => 10650205472046088
  | 4  => 114400895422071272
  | 5  => 865765457970439002
  | 6  => 5167556283470759281
  | 7  => 25873267514846749316
  | 8  => 112960866038440254642
  | 9  => 441586704222469624514
  | 10 => 1575508764567418958656
  | 11 => 5204548738202284644633
  | 12 => 16096607098138300780117
  | 13 => 47022397744819166215610
  | 14 => 130674137244740761470068
  | 15 => 347480909266861536867781
  | 16 => 888475136395973023834745
  | 17 => 2193392596311982911813340
  | 18 => 5246428093324555229779817
  | 19 => 12195354468695889283701890
  | _  => PUNIT

theorem pairDPVal_eq_pairTbl {q : Nat} (hq1 : 1 ≤ q) (hq19 : q ≤ Q_SPLIT) :
    pairDPVal q = pairTbl q := by
  have hq : q ≤ 19 := hq19
  interval_cases q
  · exact pairDPVal_1
  · exact pairDPVal_2
  · exact pairDPVal_3
  · exact pairDPVal_4
  · exact pairDPVal_5
  · exact pairDPVal_6
  · exact pairDPVal_7
  · exact pairDPVal_8
  · exact pairDPVal_9
  · exact pairDPVal_10
  · exact pairDPVal_11
  · exact pairDPVal_12
  · exact pairDPVal_13
  · exact pairDPVal_14
  · exact pairDPVal_15
  · exact pairDPVal_16
  · exact pairDPVal_17
  · exact pairDPVal_18
  · exact pairDPVal_19

/-! ### 2. Kernel-Checked Clean-Head `EP2_LO_256` & `M2_LO_CAP_256` Arithmetic Certificates -/

/-- Certified `2^256`-scaled upper bound on the `M`-monotone clean-head (`q = 1..19`) diagonal pair sum. -/
abbrev EP2_LO_256 : Nat := 971859682697729159617

private def ep2SumNat : Nat :=
  ((List.range Q_SPLIT).map fun i =>
    (if 6 ≤ i + 1 then 1000 else 1070) * pLoad (i + 1) * pairTbl (i + 1)).sum

private theorem ep2SumNat_eq_sum :
    ep2SumNat = ∑ i ∈ Finset.range Q_SPLIT,
      (if 6 ≤ i + 1 then 1000 else 1070) * pLoad (i + 1) * pairTbl (i + 1) := by
  have hgen (n : Nat) (f : Nat → Nat) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Finset.sum_range_succ, ih]
  exact hgen Q_SPLIT _

/-- Kernel-checked `EP2_LO_256` sum bound:
    `∑_{q=1}^{19} (if 6 ≤ q then 1000 else 1070) * pLoad q * pairTbl q ≤ EP2_LO_256 * (1000 * UNIT)`. -/
theorem ep2_lo_cert : ep2SumNat ≤ EP2_LO_256 * (1000 * UNIT) := by
  decide +kernel

/-- Kernel-checked clean-head second-moment closure against `M2_LO_CAP_256`:
    `(1000001/1000000) * ((1001/1000) * (MU_LO_160 / 2^160))^2 + (1 / M_PR) * (EP2_LO_256 / 2^256)
      ≤ M2_LO_CAP_256 / 2^256`. -/
theorem m2_lo_comb_cert :
    1000001 * 1001 ^ 2 * MU_LO_160 ^ 2 * M_PR + 1000000 * 1000 ^ 2 * 2 ^ 64 * EP2_LO_256 ≤
      1000000 * 1000 ^ 2 * M_PR * 2 ^ 64 * M2_LO_CAP_256 := by
  decide +kernel

/-! ### 3. Final Clean-Head Second-Moment Contract (`pairLoHyp_m167`) -/

/-- The weighted local fields at the rank tapes (`rkWord0` / `rkWordM`, fibers `card_rkWord0_fiber` /
    `card_rkWordM_fiber`, row multiplicities `bgsW0` / `bgsWM` listed by `BgsWOrder.bgsW0_hW` / `bgsWM_hW`). -/
private theorem pairLocalCertHypR :
    PairDPBridge.PairLocalCertHypR OccFirewall.BgsRank0 OccFirewall.BgsRankM
      OccDPBridge.rkWord0 OccDPBridge.rkWordM
      PairDPLocalData.loc1GL256 PairDPLocalData.loc2GL256 PairDPLocalABData.loc2AB256 :=
  ⟨fun l H O U _ _ _ => guardlessLocal1Bound256W0 bgsW0 BgsWOrder.bgsW0_hW l OccDPBridge.rkWord0
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWord0_fiber a) H O U,
   fun l H O U _ _ _ => guardlessLocal1Bound256WM bgsWM BgsWOrder.bgsWM_hW l OccDPBridge.rkWordM
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWordM_fiber a) H O U,
   fun l H O U _ _ _ => guardlessLocal2Bound256W0 bgsW0 BgsWOrder.bgsW0_hW l OccDPBridge.rkWord0
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWord0_fiber a) H O U,
   fun l H O U _ _ _ => guardlessLocal2Bound256WM bgsWM BgsWOrder.bgsWM_hW l OccDPBridge.rkWordM
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWordM_fiber a) H O U,
   fun buPos H Bo Op Up _ _ _ _ => guardlessLocal2ABBound256W0 bgsW0 BgsWOrder.bgsW0_hW buPos OccDPBridge.rkWord0
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWord0_fiber a) H Bo Op Up,
   fun buPos H Bo Op Up _ _ _ _ => guardlessLocal2ABBound256WM bgsWM BgsWOrder.bgsWM_hW buPos OccDPBridge.rkWordM
      (fun a => by unfold OccLocalCert.mult; convert OccDPBridge.card_rkWordM_fiber a) H Bo Op Up⟩

/-- The terminal (uniform `shapeL`) local fields, as filed. -/
private theorem pairTermCertHyp : PairDPBridge.PairTermCertHyp :=
  ⟨lgtLocal1Bound256, lgtLocal2Bound256⟩

private theorem pUnit_pos_r : (0 : ℝ) < (PUNIT : ℝ) := by
  change (0 : ℝ) < ((2 ^ 256 : Nat) : ℝ)
  rw [Nat.cast_pow]; exact pow_pos (by norm_num) 256

private theorem unit_pos_r : (0 : ℝ) < (UNIT : ℝ) := by
  change (0 : ℝ) < ((2 ^ 160 : Nat) : ℝ)
  rw [Nat.cast_pow]; exact pow_pos (by norm_num) 160

private theorem mpr_pos_r : (0 : ℝ) < (M_PR : ℝ) := by
  unfold M_PR; positivity

/-- **Complete Clean-Head (`q = 1..19`) Pair-DP Second-Moment Closure (`M167_2832`, `S = 2,823 B`):**
    Satisfies `MaxFormClosure.PairLoHyp MaxFormClosure.m2LoCapR` with ZERO `sorry` and standard axioms only. -/
theorem pairLoHyp_m167 : PairLoHyp m2LoCapR := by
  refine pairLoHyp_of_pairCoverDirect
    (pairBound := fun q => (pairTbl q : ℝ) / (PUNIT : ℝ))
    (ep2LoR := (EP2_LO_256 : ℝ) / (PUNIT : ℝ))
    (m2LoR := m2LoCapR) ?_ ?_ ?_
  · intro q hq1 hq19
    have hdp := umean_forgeDirect0_sq_le_pairDPVal pairLocalCertHypR pairTermCertHyp hq1
      (show q ≤ Q_PAIR from hq19)
    have htbl : (pairDPVal q : ℝ) = (pairTbl q : ℝ) := by exact_mod_cast pairDPVal_eq_pairTbl hq1 hq19
    rw [htbl] at hdp
    exact hdp
  · have hterm_le : ∀ i ∈ Finset.range Q_SPLIT,
        (if 6 ≤ i + 1 then (1 : ℝ) else (1070 : ℝ) / 1000) *
          binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * ((pairTbl (i + 1) : ℝ) / (PUNIT : ℝ)) ≤
        (((if 6 ≤ i + 1 then 1000 else 1070 : Nat) * pLoad (i + 1) * pairTbl (i + 1) : Nat) : ℝ) /
          (1000 * (UNIT : ℝ) * (PUNIT : ℝ)) := by
      intro i hi
      have hi19 : i + 1 ≤ Q_SPLIT := Finset.mem_range.mp hi
      have hqL : i + 1 ≤ LOAD_R97 := le_trans hi19 (by decide)
      have hpmf := binomPmfR_le_pLoad hqL
      have hfac_eq : (if 6 ≤ i + 1 then (1 : ℝ) else (1070 : ℝ) / 1000) =
          ((if 6 ≤ i + 1 then 1000 else 1070 : Nat) : ℝ) / 1000 := by
        split_ifs <;> norm_num
      have hfac_nn : 0 ≤ ((if 6 ≤ i + 1 then 1000 else 1070 : Nat) : ℝ) / 1000 := by
        split_ifs <;> positivity
      have hpair_nn : 0 ≤ (pairTbl (i + 1) : ℝ) / (PUNIT : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) pUnit_pos_r.le
      rw [hfac_eq]
      have hmul : (((if 6 ≤ i + 1 then 1000 else 1070 : Nat) : ℝ) / 1000) *
            binomPmfR (1 / (M_PR : ℝ)) LOAD_R97 (i + 1) * ((pairTbl (i + 1) : ℝ) / (PUNIT : ℝ)) ≤
          (((if 6 ≤ i + 1 then 1000 else 1070 : Nat) : ℝ) / 1000) *
            ((pLoad (i + 1) : ℝ) / (UNIT : ℝ)) * ((pairTbl (i + 1) : ℝ) / (PUNIT : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpmf hfac_nn) hpair_nn
      refine hmul.trans_eq ?_
      push_cast; ring
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.sum_div, ← Nat.cast_sum, ← ep2SumNat_eq_sum]
    have hden_pos : (0 : ℝ) < 1000 * (UNIT : ℝ) * (PUNIT : ℝ) :=
      mul_pos (mul_pos (by norm_num) unit_pos_r) pUnit_pos_r
    rw [div_le_div_iff₀ hden_pos pUnit_pos_r]
    have hcert_r : (ep2SumNat : ℝ) ≤ (EP2_LO_256 : ℝ) * (1000 * (UNIT : ℝ)) := by
      exact_mod_cast ep2_lo_cert
    nlinarith [pUnit_pos_r]
  · unfold m2LoCapR
    have hPUNIT_eq : (PUNIT : ℝ) = (2 : ℝ) ^ 256 := by
      change ((2 ^ 256 : Nat) : ℝ) = (2 : ℝ) ^ 256; norm_cast
    have hUNIT_sq : (UNIT : ℝ) ^ 2 = (2 : ℝ) ^ 64 * (PUNIT : ℝ) := by
      rw [hPUNIT_eq]
      change ((2 ^ 160 : Nat) : ℝ) ^ 2 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 256
      rw [Nat.cast_pow, ← pow_mul, ← pow_add]; norm_num
    have hden_pos : (0 : ℝ) < 1000000 * 1000 ^ 2 * (M_PR : ℝ) * (2 : ℝ) ^ 64 * (PUNIT : ℝ) :=
      mul_pos (mul_pos (mul_pos (by positivity) mpr_pos_r) (by positivity)) pUnit_pos_r
    have hcert_r :
        (1000001 : ℝ) * 1001 ^ 2 * (MU_LO_160 : ℝ) ^ 2 * (M_PR : ℝ) +
          1000000 * 1000 ^ 2 * (2 : ℝ) ^ 64 * (EP2_LO_256 : ℝ) ≤
        1000000 * 1000 ^ 2 * (M_PR : ℝ) * (2 : ℝ) ^ 64 * (M2_LO_CAP_256 : ℝ) := by
      exact_mod_cast m2_lo_comb_cert
    rw [← hPUNIT_eq]
    have hlhs_eq :
        ((1000001 : ℝ) / 1000000) * (((1001 : ℝ) / 1000) * ((MU_LO_160 : ℝ) / (UNIT : ℝ))) ^ 2 +
          (1 / (M_PR : ℝ)) * ((EP2_LO_256 : ℝ) / (PUNIT : ℝ)) =
        ((1000001 : ℝ) * 1001 ^ 2 * (MU_LO_160 : ℝ) ^ 2 * (M_PR : ℝ) +
          1000000 * 1000 ^ 2 * (2 : ℝ) ^ 64 * (EP2_LO_256 : ℝ)) /
        (1000000 * 1000 ^ 2 * (M_PR : ℝ) * (2 : ℝ) ^ 64 * (PUNIT : ℝ)) := by
      have hP : (PUNIT : ℝ) ≠ 0 := pUnit_pos_r.ne'
      have hM : (M_PR : ℝ) ≠ 0 := mpr_pos_r.ne'
      have h64 : (2 : ℝ) ^ 64 ≠ 0 := by positivity
      rw [mul_pow, div_pow, div_pow, hUNIT_sq]
      field_simp [hP, hM, h64]
    have hrhs_eq : (M2_LO_CAP_256 : ℝ) / (PUNIT : ℝ) =
        (1000000 * 1000 ^ 2 * (M_PR : ℝ) * (2 : ℝ) ^ 64 * (M2_LO_CAP_256 : ℝ)) /
        (1000000 * 1000 ^ 2 * (M_PR : ℝ) * (2 : ℝ) ^ 64 * (PUNIT : ℝ)) := by
      have hP : (PUNIT : ℝ) ≠ 0 := pUnit_pos_r.ne'
      have hM : (M_PR : ℝ) ≠ 0 := mpr_pos_r.ne'
      have h64 : (2 : ℝ) ^ 64 ≠ 0 := by positivity
      field_simp [hP, hM, h64]
    rw [hlhs_eq, hrhs_eq]
    exact div_le_div_of_nonneg_right hcert_r hden_pos.le

end ShrincsGolfCandidate.M167_2832.PairDPSummary
