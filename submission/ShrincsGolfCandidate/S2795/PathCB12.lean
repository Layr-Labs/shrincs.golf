import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB12 : midW mB 12 12 (P512.init 12 mB.T) (fun V => run1 1 313 171 50 12 OP12 ON12 V fun V => run0 1 313 171 50 12 OP02 ON02 V (cmp mB 12 50 48 47 10056354 3188121 1050959)) = 1 := by decide +kernel
theorem ldB12 : Ld mB 12 50 48 47 10056354 3188121 1050959 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB12
end P512E
