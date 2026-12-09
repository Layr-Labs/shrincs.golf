import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA11 : midW mA 11 12 (P512.init 11 mA.T) (fun V => run1 0 288 146 50 11 OP11 ON11 V fun V => run0 0 288 146 50 11 OP01 ON01 V (cmp mA 11 50 48 47 4909429 564040 108144)) = 1 := by decide +kernel
theorem ldA11 : Ld mA 11 50 48 47 4909429 564040 108144 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA11
end P512E
