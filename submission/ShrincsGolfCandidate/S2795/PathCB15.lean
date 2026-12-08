import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB15 : midW mB 15 12 (P512.init 15 mB.T) (fun V => run1 1 313 171 50 15 OP12 ON12 V fun V => run0 1 313 171 50 15 OP02 ON02 V (cmp mB 15 50 48 47 70296861 22125976 7508051)) = 1 := by decide +kernel
theorem ldB15 : Ld mB 15 50 48 47 70296861 22125976 7508051 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB15
end P512E
