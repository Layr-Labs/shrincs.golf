import ShrincsGolfCandidate.Bgs4.Machine.WidthForestOwnerBody
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorVerify
import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorLayout
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthHooks
set_option maxRecDepth 30000

theorem actualChain : Chain := by
  letI : WidthLift.Gate verifyMirror (Images.VR_PC_run_chain+92#64) := verifyGate_1b3c
  exact WidthLiftChain.runChain_spec mirrorVerChain

theorem leafGate : Gate 0x11ac := WidthLift.gate_run (verifyLocation 0)
theorem nodeGate : Gate 0x12fc := WidthLift.gate_run (verifyLocation 1)
theorem authGate : Gate 0x13d0 := WidthLift.gate_run (verifyLocation 2)
#print axioms actualChain
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyForest
