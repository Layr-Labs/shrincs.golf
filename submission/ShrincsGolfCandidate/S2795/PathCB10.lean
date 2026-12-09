import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB10 : midW mB 10 12 (P512.init 10 mB.T) (fun V => run1 1 313 171 50 10 OP12 ON12 V fun V => run0 1 313 171 50 10 OP02 ON02 V (cmp mB 10 50 48 47 2369768 759186 245077)) = 1 := by decide +kernel
theorem ldB10 : Ld mB 10 50 48 47 2369768 759186 245077 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB10
end P512E
