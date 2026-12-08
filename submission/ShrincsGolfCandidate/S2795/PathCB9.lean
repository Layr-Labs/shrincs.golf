import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB9 : midW mB 9 12 (P512.init 9 mB.T) (fun V => run1 1 313 171 50 9 OP12 ON12 V fun V => run0 1 313 171 50 9 OP02 ON02 V (cmp mB 9 50 48 47 1086710 350601 111914)) = 1 := by decide +kernel
theorem ldB9 : Ld mB 9 50 48 47 1086710 350601 111914 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB9
end P512E
