import ShrincsGolf
import ShrincsGolfCandidate.ShrincsCertification
import ShrincsGolfCandidate.ShrincsSplitExperiment
import ShrincsGolfCandidate.ShrincsHypertreeSecurity
import ShrincsGolfCandidate.ShrincsForsSecurity
import ShrincsGolfCandidate.ShrincsHypertreeTranscript
import ShrincsGolfCandidate.ShrincsAdaptiveTargets
import ShrincsGolfCandidate.ShrincsVerifyExit
import ShrincsGolfCandidate.ShrincsForsRootsHash
import ShrincsGolfCandidate.ShrincsVerificationCycles
import ShrincsGolfCandidate.ShrincsKeygenLeafExecution

namespace ShrincsGolf.Challenge

def submission : ShrincsGolf.Submission := ShrincsGolfCandidate.ShrincsMachine.submission

theorem signature_bytes : submission.sizes.signature = 5776 := rfl

theorem layout_offsets : submission.layout =
  { message := 192, secretKey := 128, publicKey := 160, signature := 224 } := rfl

set_option maxRecDepth 10000 in
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
    (submission.image .verify).byteSize = 11224 := by
  change ShrincsGolfCandidate.ShrincsMachine.keygenImage.byteSize +
    ShrincsGolfCandidate.ShrincsMachine.signImage.byteSize +
    ShrincsGolfCandidate.ShrincsMachine.verifyImage.byteSize = 11224
  rcases ShrincsGolfCandidate.ShrincsMachine.image_sizes with ⟨keygen, sign, verify⟩
  rw [keygen, sign, verify]

/-- These are the remaining machine and security obligations. This conditional
bridge is not the unconditional `certificate` required by the verifier. -/
theorem certificate_of_obligations
    (refines : ShrincsGolfCandidate.ShrincsCertification.OutputRefines)
    (blocks : ShrincsGolfCandidate.ShrincsCertification.BlockBounds submission
      ShrincsGolfCandidate.ShrincsContract.blockLimit)
    (security : submission.Security)
    (termination : submission.Termination) :
    ShrincsGolf.Certificate submission 11552000 :=
  ShrincsGolfCandidate.ShrincsCertification.assemble refines blocks
    ShrincsGolfCandidate.ShrincsVerificationCycles.verification_cycles security termination

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate_of_obligations
