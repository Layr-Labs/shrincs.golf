import ShrincsGolfCandidate.M167_2832.SecO5Full
import ShrincsGolfCandidate.M167_2832.Pis2Bridge
import ShrincsGolfCandidate.M167_2832.Pis2Family

/-!
# `M167_2832` Final Closure & Parameterized Certificate (`SecFinish.lean`, PIS-2 port onto S 2823)

Zero dependency on `Machine/`. Assembles (PIS-2: the chain starts of a non-pad WOTS+C leaf are a cubic over
`GF(2^128)` in two PRF answers; skip rule B, K = 6):
1. `O5_m167_full` lives in `SecO5Full` (same namespace; moved so that `Pis2Hop` can use it).
2. `ideal_secure_of_pis`: `IdealSecure (sizes := M167Sizes) idealProgram` from three inputs:
   a 4-wise PIS family `F` (WP1; concrete `Pis2.pisFamily` in `Pis2Family`), the skip rule at the signer's
   target `Pis2.SkipRuleW` (WP3) and the transfer `Pis2.PisTransfer F` (T1, WP4); the bill is
   `Pis2.pis_closure` (D1-D6, P2) with the base's `O5_m167_full` (`TwoTier.StrongFacts`).
3. `ideal_secure_m167` and `m167_certificate_of_machine` (`C ≤ 560,800`), the base's signatures (`hPair`).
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
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecDisclosed
open ShrincsGolfCandidate.M167_2832.SecPatch
open ShrincsGolfCandidate.M167_2832.SecOverlay
open ShrincsGolfCandidate.M167_2832.SecSignSecrets
open ShrincsGolfCandidate.M167_2832.SecDetached
open ShrincsGolfCandidate.M167_2832.SecProjH
open ShrincsGolfCandidate.M167_2832.SecProjO2
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
open ShrincsGolfCandidate.M167_2832.Pis2 (PisFamily SkipRuleW PisTransfer pisFamily)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (detGame ind ind_of ind_of_not probEvent_eq_ev_ind ev_const)
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail (exp_neg255_le)
open scoped BigOperators ENNReal

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1000
set_option autoImplicit false
attribute [local irreducible] M_WOTS sampleFullSecrets allDomain

/-! ### 2. PIS-2 closure: `IdealSecure` from the family, the skip rule and the transfer -/

/-- **Ideal security of the PIS-2 scheme**, from a 4-wise family, the skip rule and T1. The bill is
`Pis2.pis_closure` (D1-D6) with the unchanged `betaM167` / `O5_m167_full`: PIS-2 adds no term. -/
theorem ideal_secure_of_pis (hPair : TwoTier.StrongFacts) (F : PisFamily) (hskip : SkipRuleW)
    (hT1 : PisTransfer F) : IdealSecure (sizes := M167Sizes) idealProgram := by
  intro adv Q hQ1
  by_cases hQlo : Q < Q_MIN_M167
  · rw [security_below_keygen adv Q hQlo]; exact bot_le
  · have hQge : Q_MIN_M167 ≤ Q := Nat.le_of_not_lt hQlo
    by_cases hQhi : Q ≤ 2 ^ 127
    · exact Pis2.pis_closure F hPair hskip adv hQge hQhi _ (hT1 adv Q)
    · have hge : (2 ^ 127 : ℕ) ≤ Q := Nat.le_of_not_le hQhi
      have hge' : (2 : ℝ≥0∞) ^ 127 ≤ (Q : ℝ≥0∞) := by exact_mod_cast hge
      have h1 : (1 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) / 2 ^ SECURITY_BITS := by
        rw [show SECURITY_BITS = 127 from rfl,
          ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
        exact hge'
      exact probEvent_le_one.trans h1

/-! ### 2b. The three inputs (owners: WP1 / WP3 / WP4). Until they land these are the ONLY open items of
the final assembly; each is a named declaration so that the integrator swaps in the proved one.
`Pis2.pisFamily` (with WP1's `fourWise`) and `Pis2.PisTransfer` live in `Pis2Family` (below T1's file). -/

/-- WP3 (VAST3): the capped signer target discloses at most 3 starts
(`SecProjO2.wotsTarget_seedDigits_le`, from WP3's capped `wotsTarget := firstSomeSkip ...`). -/
theorem skipRuleW_holds : SkipRuleW := fun _ _ _ _ h => wotsTarget_seedDigits_le h

/-- T1 for the concrete family: the per-table transfer on PIS-2 secrets (`SecDetached.real_le_detached_plus_cap`,
T1 part 3, P1; D7 `SecOverlay.fullOverlay_law_pis`, P2) transported to `sampleFullSecretsPIS pisFamily` by P2's
sampler bridge `Pis2.pisTransfer_of_concrete`. -/
theorem pisTransfer_holds : PisTransfer pisFamily :=
  Pis2.pisTransfer_of_concrete pisFamily (fun _ _ => rfl) real_le_detached_plus_cap

/-- **Main Ideal Security Theorem for `M167_2832` (`S = 2,803 B`, PIS-2, centred bound).** -/
theorem ideal_secure_m167 (hPair : TwoTier.StrongFacts) :
    IdealSecure (sizes := M167Sizes) idealProgram :=
  ideal_secure_of_pis hPair pisFamily skipRuleW_holds pisTransfer_holds

/-! ### 3. Parameterized `ShrincsGolf.Certificate` Assembly -/

/-- Complete `M167_2832` certificate parameterized over any RV64IM `(layout, image)` satisfying
    machine refinement, termination, and verification-cycle bounds. -/
theorem m167_certificate_of_machine
    {layout : Layout} {image : Program → Riscv.Image} {C : Nat}
    (hPair : TwoTier.StrongFacts)
    (hadm : (m167Sub layout image).Admission)
    (href : OutputRefines layout image)
    (hcomp : CompRefines layout image)
    (hcalls : CallsDom layout image)
    (hcyc : (m167Sub layout image).VerificationCycles C)
    (hclim : C ≤ 560600)
    (hterm : (m167Sub layout image).Termination) :
    ShrincsGolf.Certificate (m167Sub layout image) C where
  admission := hadm
  completeness := submission_completeness href
  compressionBudgets := submission_compressionBudgets href hcomp
  verificationCycles := hcyc
  verificationCycleLimit := hclim
  verificationCompressionLimit := submission_verificationCompressionLimit hcomp
  security := submission_security_of_ideal layout image (ideal_secure_m167 hPair) href hcalls
  termination := hterm

end ShrincsGolfCandidate.M167_2832.SecFinish
