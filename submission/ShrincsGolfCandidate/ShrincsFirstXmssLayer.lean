import ShrincsGolfCandidate.ShrincsWotsSignaturePointer

/-! Complete first XMSS layer: WOTS recovery, compression, and authentication. -/
namespace ShrincsGolfCandidate.ShrincsFirstXmssLayer
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def returned (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsXmssAuthExecution.returned hash (ShrincsWotsCompressExecution.firstResult hash s)

theorem execute_layer (hash : Hash) (s : MachineState) (hp : s.pc = 4784)
    (hsp : s.getReg .x2 = 16776288) (fuel : Nat) :
    let w := ShrincsWotsFirstLayerChains.trace hash s
    let a := ShrincsXmssAuthExecution.trace hash (ShrincsWotsCompressExecution.firstResult hash s)
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+437389) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+424165-w.steps+9864-a.steps) (returned hash s))).charge
        (6359+w.cycles+a.cycles) (w.blocks+19) := by
  dsimp only
  rw [show fuel+437389 = (fuel+9915)+427474 by omega,
    ShrincsWotsCompressExecution.execute_first_layer hash s hp hsp (fuel+9915)]
  have hw := (ShrincsWotsFirstLayerChains.trace_bounds hash s).1
  rw [show fuel+9915+424165-(ShrincsWotsFirstLayerChains.trace hash s).steps =
    (fuel+424165-(ShrincsWotsFirstLayerChains.trace hash s).steps)+9915 by omega]
  rw [ShrincsXmssAuthExecution.execute_auth hash _ 2416 _
    (ShrincsWotsCompressExecution.result_pc hash s) (ShrincsWotsSignaturePointer.first_stack hash s)
    (ShrincsWotsSignaturePointer.first_pointer hash s) (by decide) (by decide), charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+424165-(ShrincsWotsFirstLayerChains.trace hash s).steps+9864-
      (ShrincsXmssAuthExecution.trace hash (ShrincsWotsCompressExecution.firstResult hash s)).steps)
    (returned hash s))).charge
      (6308+(ShrincsWotsFirstLayerChains.trace hash s).cycles+
        ((ShrincsXmssAuthExecution.trace hash (ShrincsWotsCompressExecution.firstResult hash s)).cycles+51))
      ((ShrincsWotsFirstLayerChains.trace hash s).blocks+10+9) = _
  rw [show 6308+(ShrincsWotsFirstLayerChains.trace hash s).cycles+
      ((ShrincsXmssAuthExecution.trace hash (ShrincsWotsCompressExecution.firstResult hash s)).cycles+51) =
    6359+(ShrincsWotsFirstLayerChains.trace hash s).cycles+
      (ShrincsXmssAuthExecution.trace hash (ShrincsWotsCompressExecution.firstResult hash s)).cycles by omega]

theorem returned_pc (hash : Hash) (s : MachineState) : (returned hash s).pc = 4904 :=
  ShrincsXmssAuthExecution.returned_pc hash _ 2416 (ShrincsWotsSignaturePointer.first_pointer hash s)

theorem bounds (hash : Hash) (s : MachineState) :
    let w := ShrincsWotsFirstLayerChains.trace hash s
    let a := ShrincsXmssAuthExecution.trace hash (ShrincsWotsCompressExecution.firstResult hash s)
    6359+w.cycles+a.cycles ≤ 605897 ∧ w.blocks+19 ≤ 544 := by
  dsimp only
  have hw := ShrincsWotsFirstLayerChains.trace_bounds hash s
  have ha := ShrincsXmssAuthExecution.bounds hash (ShrincsWotsCompressExecution.firstResult hash s)
  constructor <;> omega

end ShrincsGolfCandidate.ShrincsFirstXmssLayer
#print axioms ShrincsGolfCandidate.ShrincsFirstXmssLayer.execute_layer
