import ShrincsGolf
import ShrincsGolfCandidate.ShrincsCertification
import ShrincsGolfCandidate.ShrincsMachineResources
import ShrincsGolfCandidate.ShrincsVerificationCycles
import ShrincsGolfCandidate.ShrincsKeygenRefinement
import ShrincsGolfCandidate.ShrincsSignRefinement
import ShrincsGolfCandidate.ShrincsVerifyRefinement
import ShrincsGolfCandidate.ShrincsSecurityCompiledTransfer
import ShrincsGolfCandidate.ShrincsSecurityProof
import ShrincsGolfCandidate.ShrincsCurrentContract
import ShrincsGolfCandidate.ShrincsOptimizedVerificationBounds

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.ShrincsMachine.submission

theorem signature_bytes : submission.sizes.signature = 5776 := by
  rfl

theorem layout_offsets : submission.layout =
  { message := 192, secretKey := 128, publicKey := 160, signature := 224 } := rfl

set_option maxRecDepth 10000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 7224 := by
  change ShrincsGolfCandidate.ShrincsMachine.keygenImage.byteSize +
    ShrincsGolfCandidate.ShrincsMachine.signImage.byteSize +
    ShrincsGolfCandidate.ShrincsMachine.verifyImage.byteSize = 7224
  rcases ShrincsGolfCandidate.ShrincsMachine.image_sizes with ⟨keygen, sign, verify⟩
  rw [keygen, sign, verify]

/-- The historical accounting remains an internal intermediate; the exported
certificate below uses the current trusted interpreter and limits. -/
private theorem legacy_certificate_of_security
    (security : LegacyGolf.Submission.Security submission) :
    LegacyGolf.Certificate submission 11552000 := by
  apply ShrincsGolfCandidate.ShrincsCertification.assemble ?_
    ShrincsGolfCandidate.ShrincsMachineResources.block_bounds
    ShrincsGolfCandidate.ShrincsVerificationCycles.verification_cycles security
    ShrincsGolfCandidate.ShrincsMachineResources.termination
  intro hash program input
  cases program with
  | keygen => exact ShrincsGolfCandidate.ShrincsKeygenRefinement.keygen_output hash input
  | sign => exact ShrincsGolfCandidate.ShrincsSignRefinement.sign_output hash input
  | verify => exact ShrincsGolfCandidate.ShrincsVerifyRefinement.verify_output hash input

theorem certificate : ShrincsGolf.Certificate submission 1155200 := by
  apply ShrincsGolfCandidate.ShrincsCurrentContract.certificate submission 11552000 1155200
    (legacy_certificate_of_security
      (ShrincsGolfCandidate.ShrincsSecurityCompiledTransfer.security
        ShrincsGolfCandidate.ShrincsSecurityProof.secure))
  · exact ShrincsGolfCandidate.ShrincsOptimizedVerificationBounds.verification_cycles
  · decide
  · exact ShrincsGolfCandidate.ShrincsOptimizedVerificationBounds.verification_compressions

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate
