import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA16 : midW mA 16 12 (P512.init 16 mA.T) (fun V => run1 0 288 146 50 16 OP11 ON11 V fun V => run0 0 288 146 50 16 OP01 ON01 V (cmp mA 16 50 48 47 159445088 18569702 3784626)) = 1 := by decide +kernel
theorem ldA16 : Ld mA 16 50 48 47 159445088 18569702 3784626 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA16
end P512E
