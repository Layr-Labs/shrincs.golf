import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB13 : midW mB 13 12 (P512.init 13 mB.T) (fun V => run1 1 313 171 50 13 OP12 ON12 V fun V => run0 1 313 171 50 13 OP02 ON02 V (cmp mB 13 50 48 47 19746917 6238539 2076993)) = 1 := by decide +kernel
theorem ldB13 : Ld mB 13 50 48 47 19746917 6238539 2076993 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB13
end P512E
