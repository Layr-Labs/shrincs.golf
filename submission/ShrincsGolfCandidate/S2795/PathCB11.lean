import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB11 : midW mB 11 12 (P512.init 11 mB.T) (fun V => run1 1 313 171 50 11 OP12 ON12 V fun V => run0 1 313 171 50 11 OP02 ON02 V (cmp mB 11 50 48 47 4966835 1581932 516162)) = 1 := by decide +kernel
theorem ldB11 : Ld mB 11 50 48 47 4966835 1581932 516162 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB11
end P512E
