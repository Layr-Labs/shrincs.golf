import ShrincsGolfCandidate.S2795.PathCB24d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB24 : run0 1 313 171 50 24 OP02 ON02 NB24 (cmp mB 24 49 48 46 10888964723 2631508325 1235782802) = 1 := by decide +kernel
theorem ldB24 : Ld mB 24 49 48 46 10888964723 2631508325 1235782802 := ld1 okB (by decide) (by decide) NB24a ot0.2 cB24
end P512E
