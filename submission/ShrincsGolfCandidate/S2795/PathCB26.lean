import ShrincsGolfCandidate.S2795.PathCB26e
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB26 : run0 1 313 171 50 26 OP02 ON02 NB26 (cmp mB 26 49 48 46 26888939840 6536229569 3137940507) = 1 := by decide +kernel
theorem ldB26 : Ld mB 26 49 48 46 26888939840 6536229569 3137940507 := ld1 okB (by decide) (by decide) NB26a ot0.2 cB26
end P512E
