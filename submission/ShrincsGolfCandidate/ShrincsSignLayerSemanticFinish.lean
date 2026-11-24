import ShrincsGolfCandidate.ShrincsSignLayerSemanticMessage
import ShrincsGolfCandidate.ShrincsSignLayerExecutionFields
import ShrincsGolfCandidate.ShrincsSignLayerSemanticAdvance
/-! The signing execution emits all 5776 bytes of the raw signature. -/
namespace ShrincsGolfCandidate.ShrincsSignLayerSemanticFinish
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLayerInvariant (Invariant)
open ShrincsSignLayerSemanticEntry (Entry)
open ShrincsSignLayerNext (current next)
open ShrincsSignLayerSigning (trace)
open ShrincsSignRawXmssField (position)
open ShrincsSignForsRawSignature (signature)
open ShrincsSignSignaturePrefix (Prefix)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem output (hash : Hash) (sk : SecretKey) (msg : Message) :
    readBuffer (evalWithAnswerFn hash (execute ShrincsMachine.signImage CYCLE_LIMIT (ShrincsSignLoadedInputs.loaded sk msg))).state 224 5776 =
      ShrincsCompact.signatureWire (signature hash sk msg) := by
  let s := ShrincsSignLoadedInputs.loaded sk msg
  let Q := Prefix (signature hash sk msg) 5
  have hstart := ShrincsSignLayerSemanticEntry.first hash sk msg
  have hInv := ShrincsSignLayerEntry.invariant hash s
  have hf := ShrincsSignLayerExecutionFields.loaded hash sk msg Q (fun fuel =>
    ShrincsSignLayerExecutionFields.finish hash (Entry hash sk msg) Q (fun k t hs h => ShrincsSignLayerSemanticAdvance.advance hash sk msg k t hs h
        (ShrincsSignLayerSemanticEntry.signed_layer hash sk msg (current k) t hs h)
        (ShrincsSignLayerSemanticMessage.next_message hash sk msg k t hs h))
      (fun t hs h => ShrincsSignLayerSemanticAdvance.last hash sk msg t hs h
        (ShrincsSignLayerSemanticEntry.signed_layer hash sk msg 4 t hs h)) 5 0
      (ShrincsSignForsRecovery.result hash s) (by decide) (by decide) (by decide) hInv hstart fuel)
  exact ShrincsSignSignaturePrefix.bytes (signature hash sk msg) _ hf
end ShrincsGolfCandidate.ShrincsSignLayerSemanticFinish
#print axioms ShrincsGolfCandidate.ShrincsSignLayerSemanticFinish.output
