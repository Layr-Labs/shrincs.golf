import ShrincsGolfCandidate.S2795.PathCB21d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB21 : run0 1 313 171 50 21 OP02 ON02 NB21 (cmp mB 21 49 48 46 2554622254 613720261 278641243) = 1 := by decide +kernel
theorem ldB21 : Ld mB 21 49 48 46 2554622254 613720261 278641243 := ld1 okB (by decide) (by decide) NB21a ot0.2 cB21
end P512E
