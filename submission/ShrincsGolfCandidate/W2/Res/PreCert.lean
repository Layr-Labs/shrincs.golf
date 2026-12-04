import ShrincsGolfCandidate.W2.Prog.Images
import ShrincsGolfCandidate.W2.Res.Keygen
import ShrincsGolfCandidate.W2.Res.Sign
import ShrincsGolfCandidate.W2.Res.Verify
import ShrincsGolfCandidate.W2.Res.Honest

/-!
# Wave 2A Pre-Certificate Assembly (7 / 8 `ShrincsGolf.Certificate` Fields)

Assembles all non-security components of `ShrincsGolf.Certificate W2_SUBMISSION 508712`
(`S = 4,228 B`, `C = 508,712`, `A = 4,804 B`, `layout = {0, 32, 64, 128}`):
* `W2_refines : Refines W2_SUBMISSION` (all 3 RV64IM programs refined to `W2.Spec`)
* `W2_admission`, `W2_completeness`, `W2_compressionBudgets`, `W2_verificationCycles`,
  `W2_verificationCycleLimit`, `W2_verificationCompressionLimit`, `W2_termination`
* `W2_security_of_spec` and `W2_certificate_of_spec_security` — single-argument plug-in
  for `W2.Sec` (`specSecurityExperiment` EUF-CMA bound).
-/

namespace ShrincsGolfCandidate.W2.Res
open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog
open ShrincsGolfCandidate.W2.Ref

/-- Full 3-program refinement (`keygen`, `sign`, `verify`) of `W2_SUBMISSION` to `W2.Spec`. -/
theorem W2_refines : Refines W2_SUBMISSION :=
  { sizes_eq := rfl
    keygen := W2_keygen_refines
    sign := W2_sign_refines
    verify := verify_refines W2_SUBMISSION rfl rfl rfl }

/-- Wave 2 completeness (`1 - FAILURE ≤ Pr[everyMessageSucceeds]`). -/
theorem W2_completeness : W2_SUBMISSION.Completeness :=
  completeness_of_refines W2_refines

/-- Wave 2 compression moment budgets for `.keygen` and `.sign`. -/
theorem W2_compressionBudgets : W2_SUBMISSION.CompressionBudgets :=
  compressionBudgets_of_refines W2_refines

/-- Wave 2 tight verification cycle bound (`C = 508,712`). -/
theorem W2_verificationCycles : W2_SUBMISSION.VerificationCycles 508712 :=
  verify_cycles_tight W2_SUBMISSION rfl rfl rfl

/-- Wave 2 verification cycle allowance (`508,712 ≤ 4,228 * 200 = 845,600`). -/
theorem W2_verificationCycleLimit :
    508712 ≤ W2_SUBMISSION.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by
  decide

/-- Wave 2 universal verification compression limit. -/
theorem W2_verificationCompressionLimit : W2_SUBMISSION.VerificationCompressionLimit :=
  verify_compression_limit W2_SUBMISSION rfl rfl rfl

/-- Wave 2 universal termination across all three programs (`keygen`, `sign`, `verify`). -/
theorem W2_termination : W2_SUBMISSION.Termination := by
  intro hash prog input
  cases prog with
  | keygen => exact W2_keygen_termination hash input
  | sign => exact W2_sign_termination hash input
  | verify => exact verify_termination W2_SUBMISSION rfl rfl rfl hash input

/-- Transfer a `W2.Spec.specSecurityExperiment` EUF-CMA theorem to `W2_SUBMISSION.Security`. -/
theorem W2_security_of_spec
    (hsec : ∀ (adversary : Adversary Spec.W2_SIZES) (Q : Nat), 1 ≤ Q →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary]
        ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    W2_SUBMISSION.Security := by
  intro adversary Q hQ
  rw [securityExperiment_eq_spec W2_refines adversary]
  exact hsec adversary Q hQ

/-- Complete `ShrincsGolf.Certificate W2_SUBMISSION 508712` given `W2_SUBMISSION.Security`. -/
theorem W2_certificate_of_security (hsec : W2_SUBMISSION.Security) :
    Certificate W2_SUBMISSION 508712 :=
  { admission := W2_admission
    completeness := W2_completeness
    compressionBudgets := W2_compressionBudgets
    verificationCycles := W2_verificationCycles
    verificationCycleLimit := W2_verificationCycleLimit
    verificationCompressionLimit := W2_verificationCompressionLimit
    security := hsec
    termination := W2_termination }

/-- Complete `ShrincsGolf.Certificate W2_SUBMISSION 508712` given `specSecurityExperiment` security. -/
theorem W2_certificate_of_spec_security
    (hsec : ∀ (adversary : Adversary Spec.W2_SIZES) (Q : Nat), 1 ≤ Q →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary]
        ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    Certificate W2_SUBMISSION 508712 :=
  W2_certificate_of_security (W2_security_of_spec hsec)

end ShrincsGolfCandidate.W2.Res

#print axioms ShrincsGolfCandidate.W2.Res.W2_refines
#print axioms ShrincsGolfCandidate.W2.Res.W2_completeness
#print axioms ShrincsGolfCandidate.W2.Res.W2_compressionBudgets
#print axioms ShrincsGolfCandidate.W2.Res.W2_verificationCycles
#print axioms ShrincsGolfCandidate.W2.Res.W2_verificationCycleLimit
#print axioms ShrincsGolfCandidate.W2.Res.W2_verificationCompressionLimit
#print axioms ShrincsGolfCandidate.W2.Res.W2_termination
#print axioms ShrincsGolfCandidate.W2.Res.W2_certificate_of_spec_security
