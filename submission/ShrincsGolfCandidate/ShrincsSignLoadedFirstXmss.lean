import ShrincsGolfCandidate.ShrincsSignForsFirstLayer
import ShrincsGolfCandidate.ShrincsSignRawXmssField
import ShrincsGolfCandidate.ShrincsSignXmssPathEntryValues
/-! Register and message premises for the first typed XMSS signature of the loaded signing execution. -/
namespace ShrincsGolfCandidate.ShrincsSignLoadedFirstXmss
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignLoadedInputs (loaded)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

theorem entry (hash : Hash) (sk : SecretKey) (msg : Message) :
    let s := ShrincsSignForsRecovery.result hash (loaded sk msg)
    ShrincsSignXmssPathEntryValues.Entry s ∧
    ShrincsSignLayerPositionValues.Registers (ShrincsSignRawXmssField.position hash sk msg 0) s ∧
    s.getReg .x22 = 5 ∧ ShrincsBytes.unpack (ShrincsSignForsCompressionMessage.message s) = ShrincsSignRawXmssField.message hash sk msg 0 := by
  dsimp only
  have h := ShrincsSignForsFirstMessage.message hash sk msg
  rw [ShrincsSignForsCompressionWots.first_message] at h
  have hk (t : MachineState) (a : BitVec 256) : (ShrincsSignForsRootCompression.returned t a).getReg .x22 = 5 := rfl
  exact ⟨ShrincsSignXmssPathEntryValues.first _ _,ShrincsSignForsFirstLayer.position hash sk msg,hk _ _,h⟩
end ShrincsGolfCandidate.ShrincsSignLoadedFirstXmss
#print axioms ShrincsGolfCandidate.ShrincsSignLoadedFirstXmss.entry
