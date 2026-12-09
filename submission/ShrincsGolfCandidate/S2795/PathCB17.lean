import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB17 : midW mB 17 12 (P512.init 17 mB.T) (fun V => run1 1 313 171 50 17 OP12 ON12 V fun V => run0 1 313 171 50 17 OP02 ON02 V (cmp mB 17 49 48 47 299392739 71902103 24850817)) = 1 := by decide +kernel
theorem ldB17 : Ld mB 17 49 48 47 299392739 71902103 24850817 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB17
end P512E
