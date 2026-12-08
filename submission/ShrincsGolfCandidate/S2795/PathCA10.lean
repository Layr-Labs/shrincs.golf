import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA10 : midW mA 10 12 (P512.init 10 mA.T) (fun V => run1 0 288 146 50 10 OP11 ON11 V fun V => run0 0 288 146 50 10 OP01 ON01 V (cmp mA 10 50 48 47 2212343 253658 47963)) = 1 := by decide +kernel
theorem ldA10 : Ld mA 10 50 48 47 2212343 253658 47963 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA10
end P512E
