import ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestRun
import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorSign
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestFinal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Images
local instance : WidthLift.Gate WidthHooks.signMirror (SG_PC_run_chain+92#64) := WidthHooks.signGate_1a0c
theorem forest : WidthSignForestContract.Contract := WidthSignForestRun.of_owner WidthSignForestOwner.build
#print axioms forest
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignForestFinal
