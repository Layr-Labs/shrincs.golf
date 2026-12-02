import ShrincsGolfCandidate.ShrincsForsRootsCall
import ShrincsGolfCandidate.ShrincsLegacyVerifyImage

/-! The compiled helper prepares the 160-byte FORS roots hash. -/
namespace ShrincsGolfCandidate.ShrincsLegacyForsRootsHelper
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  let regs := RegFile.init.set .x2 (.c 16776288)
  let regs := regs.set .x1 (.c 5196)
  let regs := regs.set .x10 (.c 16777064)
  let regs := regs.set .x11 (.c 16776424)
  let regs := regs.set .x12 (.c 160)
  { SymState.init with regs := regs }

shrincs_block frame := pathRun {} ShrincsLegacyVerifyImage.image 0 5000 6908 entry
theorem obligations (s : MachineState) : frame.res.obligs s := by
  exact True.intro

end ShrincsGolfCandidate.ShrincsLegacyForsRootsHelper
