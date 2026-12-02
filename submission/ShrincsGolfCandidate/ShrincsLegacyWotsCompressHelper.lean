import ShrincsGolfCandidate.ShrincsWotsCompressCall
import ShrincsGolfCandidate.ShrincsLegacyVerifyImage
import ShrincsGolfCandidate.ShrincsWotsCompressHelper

/-! The compiled helper prepares the 560-byte WOTS endpoints hash. -/
namespace ShrincsGolfCandidate.ShrincsLegacyWotsCompressHelper
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776288)
  let regs := regs.set .x1 (.c 5280)
  let regs := regs.set .x10 (.c 16777064)
  let regs := regs.set .x11 (.c 16776424)
  let regs := regs.set .x12 (.c 560)
  { SymState.init with regs := regs }

shrincs_block frame := pathRun {} ShrincsLegacyVerifyImage.image 0 12000 6908 entry
theorem obligations (s : MachineState) : frame.res.obligs s := by
  exact True.intro

end ShrincsGolfCandidate.ShrincsLegacyWotsCompressHelper
