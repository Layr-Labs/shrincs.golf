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
import ShrincsGolfCandidate.ShrincsKeygenInput
import ShrincsGolfCandidate.ShrincsKeygenWotsEndpoints
import ShrincsGolfCandidate.ShrincsKeygenTreeInput
import ShrincsGolfCandidate.ShrincsKeygenCompressPayload
import ShrincsGolfCandidate.ShrincsKeygenCompressContext
import ShrincsGolfCandidate.ShrincsKeygenCompressWords0
import ShrincsGolfCandidate.ShrincsKeygenLeafRefinement
import ShrincsGolfCandidate.ShrincsKeygenRefinement

import ShrincsGolfCandidate.ShrincsHypertreeInputMemory

import ShrincsGolfCandidate.ShrincsWotsChainRefinement

import ShrincsGolfCandidate.ShrincsWotsReferenceDigits

import ShrincsGolfCandidate.ShrincsPrivateExperiment
import ShrincsGolfCandidate.ShrincsForsAuthRefinement
import ShrincsGolfCandidate.ShrincsXmssAuthRefinement
import ShrincsGolfCandidate.ShrincsSignatureSlices

import ShrincsGolfCandidate.ShrincsSignatureMemory

import ShrincsGolfCandidate.ShrincsHypertreeStep
import ShrincsGolfCandidate.ShrincsForsAuthRecovery

import ShrincsGolfCandidate.ShrincsHypertreeLoaded
import ShrincsGolfCandidate.ShrincsForsLeafRefinement
import ShrincsGolfCandidate.ShrincsForsDecodedIndices
import ShrincsGolfCandidate.ShrincsForsRootMemory
import ShrincsGolfCandidate.ShrincsVerifyRefinement

import ShrincsGolfCandidate.ShrincsSignPrefixRefinement
import ShrincsGolfCandidate.ShrincsSignCompressQuery
import ShrincsGolfCandidate.ShrincsSignLeafRefinement
import ShrincsGolfCandidate.ShrincsRvRebind
import ShrincsGolfCandidate.ShrincsSignForsInputFrames
import ShrincsGolfCandidate.ShrincsSignForsSecretContext
import ShrincsGolfCandidate.ShrincsSignForsTreeRefinement

import ShrincsGolfCandidate.ShrincsSignForsSignatureValues
import ShrincsGolfCandidate.ShrincsSignForsGenerationMemory
import ShrincsGolfCandidate.ShrincsSignForsGenerationTable
import ShrincsGolfCandidate.ShrincsSecurityFiniteTable

import ShrincsGolfCandidate.ShrincsSecurityFixedCount

import ShrincsGolfCandidate.ShrincsSignOutputEncoding
import ShrincsGolfCandidate.ShrincsSignForsSiblingPathValues
import ShrincsGolfCandidate.ShrincsSignForsRecoveryEntryValues
import ShrincsGolfCandidate.ShrincsSignForsIterationSlots
import ShrincsGolfCandidate.ShrincsSignForsDecodeInputs
import ShrincsGolfCandidate.ShrincsSignForsCompressionWots
import ShrincsGolfCandidate.ShrincsSignWotsPrfValue
import ShrincsGolfCandidate.ShrincsSignWotsPublicContext
import ShrincsGolfCandidate.ShrincsSignWotsDigitValues
import ShrincsGolfCandidate.ShrincsSecurityOccupancyTape
import ShrincsGolfCandidate.ShrincsSecurityDigestSemantics

import ShrincsGolfCandidate.ShrincsSignForsRecoveryRefinement
import ShrincsGolfCandidate.ShrincsSignRawHypertreeField
import ShrincsGolfCandidate.ShrincsSignForsRawSignature
import ShrincsGolfCandidate.ShrincsSignWotsChainNodes
import ShrincsGolfCandidate.ShrincsSecurityDigestPrior

import ShrincsGolfCandidate.ShrincsSecuritySignerDigest
import ShrincsGolfCandidate.ShrincsSignWotsElementValue

import ShrincsGolfCandidate.ShrincsSignForsGenerationValues
import ShrincsGolfCandidate.ShrincsSignWotsInputMemory
import ShrincsGolfCandidate.ShrincsSignWotsStoreValues
import ShrincsGolfCandidate.ShrincsSignRawXmssField
import ShrincsGolfCandidate.ShrincsSignXmssSiblingValues
import ShrincsGolfCandidate.ShrincsSignXmssRecoveryClimb
import ShrincsGolfCandidate.ShrincsSecurityDigestHistory

import ShrincsGolfCandidate.ShrincsSignForsGeneratedFields
import ShrincsGolfCandidate.ShrincsSignForsFirstMessage
import ShrincsGolfCandidate.ShrincsSignWotsSignatureLoop
import ShrincsGolfCandidate.ShrincsSignForsRecoveryInput
import ShrincsGolfCandidate.ShrincsSignXmssPathEntryValues
import ShrincsGolfCandidate.ShrincsSecurityDigestGame
import ShrincsGolfCandidate.ShrincsSignWotsRecoveryStepQuery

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

/-- Signing output correctness and security remain to be proved.
This conditional bridge is not the unconditional `certificate` required by the verifier. -/
theorem certificate_of_obligations
    (sign_refines : ∀ hash (input : ShrincsGolf.Input submission.sizes .sign),
      (evalWithAnswerFn hash (submission.run .sign input)).output =
        evalWithAnswerFn hash
          (ShrincsGolfCandidate.ShrincsContract.program ShrincsGolfCandidate.ShrincsMachine.publicSeed .sign input))
    (security : submission.Security) :
    ShrincsGolf.Certificate submission 11552000 := by
  apply ShrincsGolfCandidate.ShrincsCertification.assemble ?_
    ShrincsGolfCandidate.ShrincsMachineResources.block_bounds
    ShrincsGolfCandidate.ShrincsVerificationCycles.verification_cycles security
    ShrincsGolfCandidate.ShrincsMachineResources.termination
  intro hash program input
  cases program with
  | keygen => exact ShrincsGolfCandidate.ShrincsKeygenRefinement.keygen_output hash input
  | sign => exact sign_refines hash input
  | verify => exact ShrincsGolfCandidate.ShrincsVerifyRefinement.verify_output hash input

end ShrincsGolf.Challenge

#print axioms ShrincsGolf.Challenge.signature_bytes
#print axioms ShrincsGolf.Challenge.layout_offsets
#print axioms ShrincsGolf.Challenge.algorithm_bytes
#print axioms ShrincsGolf.Challenge.certificate_of_obligations
