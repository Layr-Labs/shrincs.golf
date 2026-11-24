import ShrincsGolfCandidate.ShrincsSignForsFirstMessage
import ShrincsGolfCandidate.ShrincsSignLayerPositionValues
/-! The first WOTS signature starts from the message and XMSS position of the raw reference signer. -/
namespace ShrincsGolfCandidate.ShrincsSignForsFirstLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLoadedInputs (loaded)
open ShrincsSignForsDecodeEntry (digestAnswer)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

export ShrincsSignForsFirstMessage (message)

theorem position (hash : Hash) (sk : SecretKey) (msg : Message) :
    ShrincsSignLayerPositionValues.Registers (SLHDSA.LayerPosition.initial ShrincsSha2.validated
      (ShrincsSignRawHypertreeField.parts hash sk msg)) (ShrincsSignForsRecovery.result hash (loaded sk msg)) := by
  let s := loaded sk msg
  let a := digestAnswer hash s
  let t := ShrincsSignForsGeneration.result hash s
  obtain ⟨ht,hl,hi⟩ := ShrincsSignForsRecoveryEntryValues.entry hash s
  have hv := ShrincsSignForsRecoveryValues.recovery_values hash t a (ShrincsForsLoaded.treeBits a) (ShrincsForsLoaded.leafBits a) ht hl hi
  exact ShrincsSignLayerPositionValues.first (ShrincsSignForsRecovery.recovery hash t).state _ a hv.treeReg hv.leafReg
end ShrincsGolfCandidate.ShrincsSignForsFirstLayer
#print axioms ShrincsGolfCandidate.ShrincsSignForsFirstLayer.position
