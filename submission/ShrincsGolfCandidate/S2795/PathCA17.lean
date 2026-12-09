import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA17 : midW mA 17 12 (P512.init 17 mA.T) (fun V => run1 0 288 146 50 17 OP11 ON11 V fun V => run0 0 288 146 50 17 OP01 ON01 V (cmp mA 17 49 48 47 247936493 34573479 7123557)) = 1 := by decide +kernel
theorem ldA17 : Ld mA 17 49 48 47 247936493 34573479 7123557 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA17
end P512E
