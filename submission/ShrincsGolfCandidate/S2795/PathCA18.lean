import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA18 : midW mA 18 12 (P512.init 18 mA.T) (fun V => run1 0 288 146 50 18 OP11 ON11 V fun V => run0 0 288 146 50 18 OP01 ON01 V (cmp mA 18 49 48 47 452111696 63059684 13131266)) = 1 := by decide +kernel
theorem ldA18 : Ld mA 18 49 48 47 452111696 63059684 13131266 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA18
end P512E
