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
import ShrincsGolfCandidate.ShrincsMachineResources
import ShrincsGolfCandidate.ShrincsSignLeafExecution
import ShrincsGolfCandidate.ShrincsSignPairExecution
import ShrincsGolfCandidate.ShrincsSignPairCaller
import ShrincsGolfCandidate.ShrincsSignStoreMemory
import ShrincsGolfCandidate.ShrincsSignLeafCaller
import ShrincsGolfCandidate.ShrincsSignRootExecution
import ShrincsGolfCandidate.ShrincsSignForsEntry
import ShrincsGolfCandidate.ShrincsSignWotsEntry
import ShrincsGolfCandidate.ShrincsSignWotsSecret
import ShrincsGolfCandidate.ShrincsSignXmssAuthCaller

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
    (signBlocks : ∀ hash (input : ShrincsGolf.Input submission.sizes .sign),
      (evalWithAnswerFn hash (submission.run .sign input)).compressions ≤
        ShrincsGolfCandidate.ShrincsContract.blockLimit .sign)
    (security : submission.Security)
    (signTermination : ∀ hash (input : ShrincsGolf.Input submission.sizes .sign),
      (evalWithAnswerFn hash (submission.run .sign input)).cycles < ShrincsGolf.CYCLE_LIMIT) :
    ShrincsGolf.Certificate submission 11552000 :=
  ShrincsGolfCandidate.ShrincsCertification.assemble refines
    (ShrincsGolfCandidate.ShrincsMachineResources.block_bounds signBlocks)
    ShrincsGolfCandidate.ShrincsVerificationCycles.verification_cycles security
    (ShrincsGolfCandidate.ShrincsMachineResources.termination signTermination)

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate_of_obligations
