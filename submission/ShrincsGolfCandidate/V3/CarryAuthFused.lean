import ShrincsGolfCandidate.V3.CarryAuth

namespace ShrincsGolfCandidate.V3.CarryAuth

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 SignCommon Rv

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

shrincs_block fused := symRunAux {} (Images.verifyCode.drop 924) 0x1e70 3 firstWord.res.st

theorem fused_eq (s : MachineState) : fused.res.toState s = state s := by
  apply MachineState.ext' <;> try rfl
  funext reg
  cases reg <;> rfl

end ShrincsGolfCandidate.V3.CarryAuth
