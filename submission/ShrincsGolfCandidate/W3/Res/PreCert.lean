import ShrincsGolfCandidate.W3.Prog.Images
import ShrincsGolfCandidate.W3.Res.Keygen
import ShrincsGolfCandidate.W3.Res.Sign
import ShrincsGolfCandidate.W3.Res.Verify
import ShrincsGolfCandidate.W3.Res.Honest

/-!
# Wave 3 Pre-Certificate Assembly (7 / 8 `ShrincsGolf.Certificate` Fields)

Assembles all non-security components of `ShrincsGolf.Certificate W3_SUBMISSION 477817`
(`B2`, `S = 3,939 B`, `C = 477817`, `A = 5,620 B`, `layout = {0, 32, 64, 128}`).
-/

namespace ShrincsGolfCandidate.W3.Res
open ShrincsGolf OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Prog
open ShrincsGolfCandidate.W3.Ref

theorem W3_refines : Refines W3_SUBMISSION :=
  { sizes_eq := rfl
    keygen := W3_keygen_refines
    sign := W3_sign_refines
    verify := verify_refines W3_SUBMISSION rfl rfl rfl }

theorem W3_completeness : W3_SUBMISSION.Completeness :=
  completeness_of_refines W3_refines

theorem W3_compressionBudgets : W3_SUBMISSION.CompressionBudgets :=
  compressionBudgets_of_refines W3_refines

theorem W3_verificationCycles : W3_SUBMISSION.VerificationCycles 477817 :=
  verify_cycles_tight W3_SUBMISSION rfl rfl rfl

theorem W3_verificationCycleLimit :
    477817 ≤ W3_SUBMISSION.sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by
  decide

theorem W3_verificationCompressionLimit : W3_SUBMISSION.VerificationCompressionLimit :=
  verify_compression_limit W3_SUBMISSION rfl rfl rfl

theorem W3_termination : W3_SUBMISSION.Termination := by
  intro hash prog input
  cases prog with
  | keygen => exact W3_keygen_termination hash input
  | sign => exact W3_sign_termination hash input
  | verify => exact verify_termination W3_SUBMISSION rfl rfl rfl hash input

theorem W3_security_of_spec
    (hsec : ∀ (adversary : Adversary Spec.W3_SIZES) (Q : Nat), 1 ≤ Q →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary]
        ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    W3_SUBMISSION.Security := by
  intro adversary Q hQ
  rw [securityExperiment_eq_spec W3_refines adversary]
  exact hsec adversary Q hQ

theorem W3_certificate_of_security (hsec : W3_SUBMISSION.Security) :
    Certificate W3_SUBMISSION 477817 :=
  { admission := W3_admission
    completeness := W3_completeness
    compressionBudgets := W3_compressionBudgets
    verificationCycles := W3_verificationCycles
    verificationCycleLimit := W3_verificationCycleLimit
    verificationCompressionLimit := W3_verificationCompressionLimit
    security := hsec
    termination := W3_termination }

theorem W3_certificate_of_spec_security
    (hsec : ∀ (adversary : Adversary Spec.W3_SIZES) (Q : Nat), 1 ≤ Q →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | specSecurityExperiment adversary]
        ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS) :
    Certificate W3_SUBMISSION 477817 :=
  W3_certificate_of_security (W3_security_of_spec hsec)

end ShrincsGolfCandidate.W3.Res
