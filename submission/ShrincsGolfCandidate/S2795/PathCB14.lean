import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB14 : midW mB 14 12 (P512.init 14 mB.T) (fun V => run1 1 313 171 50 14 OP12 ON12 V fun V => run0 1 313 171 50 14 OP02 ON02 V (cmp mB 14 50 48 47 37724541 11889815 3996778)) = 1 := by decide +kernel
theorem ldB14 : Ld mB 14 50 48 47 37724541 11889815 3996778 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB14
end P512E
