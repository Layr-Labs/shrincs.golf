import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB16 : midW mB 16 12 (P512.init 16 mB.T) (fun V => run1 1 313 171 50 16 OP12 ON12 V fun V => run0 1 313 171 50 16 OP02 ON02 V (cmp mB 16 50 48 47 128048190 40287463 13797840)) = 1 := by decide +kernel
theorem ldB16 : Ld mB 16 50 48 47 128048190 40287463 13797840 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB16
end P512E
