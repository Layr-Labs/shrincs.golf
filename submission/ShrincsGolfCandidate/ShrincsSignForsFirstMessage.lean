import ShrincsGolfCandidate.ShrincsSignForsGeneratedFields
import ShrincsGolfCandidate.ShrincsSignRawHypertreeField
import ShrincsGolfCandidate.ShrincsSignForsRecoveryRefinement
import ShrincsGolfCandidate.ShrincsSignForsRecoveryEntryValues
import ShrincsGolfCandidate.ShrincsSignForsCompressionWots
/-! The first WOTS signature starts from the message and XMSS position of the raw reference signer. -/
namespace ShrincsGolfCandidate.ShrincsSignForsFirstMessage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLoadedInputs (loaded)
open ShrincsSignForsDecodeEntry (digestAnswer)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem message (hash : Hash) (sk : SecretKey) (msg : Message) :
    ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message (ShrincsSignXmssFirstPath.result hash (loaded sk msg))) =
      ShrincsSignRawHypertreeField.message hash sk msg := by
  let s := loaded sk msg
  let a := digestAnswer hash s
  let t := ShrincsSignForsGeneration.result hash s
  obtain ⟨ht,hl,hi⟩ := ShrincsSignForsRecoveryEntryValues.entry hash s
  have h := ShrincsSignForsRecoveryRefinement.message hash t a (ShrincsForsLoaded.treeBits a) (ShrincsForsLoaded.leafBits a) ht hl hi
  rw [ShrincsVerifyReferenceFormula.address_eq] at h
  have hf : ShrincsForsRefinement.signatureVector t = (ShrincsSignForsRawSignature.signature hash sk msg).fors :=
    ShrincsSignForsGeneratedFields.fors hash sk msg
  rw [hf] at h
  exact (congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (ShrincsSignForsCompressionWots.first_message hash s)).trans h
end ShrincsGolfCandidate.ShrincsSignForsFirstMessage
#print axioms ShrincsGolfCandidate.ShrincsSignForsFirstMessage.message
