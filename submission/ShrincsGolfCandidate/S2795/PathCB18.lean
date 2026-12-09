import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB18 : midW mB 18 12 (P512.init 18 mB.T) (fun V => run1 1 313 171 50 18 OP12 ON12 V fun V => run0 1 313 171 50 18 OP02 ON02 V (cmp mB 18 49 48 47 525017781 125971517 43932110)) = 1 := by decide +kernel
theorem ldB18 : Ld mB 18 49 48 47 525017781 125971517 43932110 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB18
end P512E
