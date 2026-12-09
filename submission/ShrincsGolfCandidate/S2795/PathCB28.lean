import ShrincsGolfCandidate.S2795.PathCB28e
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB28 : run0 1 313 171 50 28 OP02 ON02 NB28 (cmp mB 28 49 48 46 63538218542 15552871122 7630902251) = 1 := by decide +kernel
theorem ldB28 : Ld mB 28 49 48 46 63538218542 15552871122 7630902251 := ld1 okB (by decide) (by decide) NB28a ot0.2 cB28
end P512E
