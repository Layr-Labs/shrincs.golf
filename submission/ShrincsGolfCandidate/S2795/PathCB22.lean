import ShrincsGolfCandidate.S2795.PathCB22d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB22 : run0 1 313 171 50 22 OP02 ON02 NB22 (cmp mB 22 49 48 46 4198349855 1010156888 463869209) = 1 := by decide +kernel
theorem ldB22 : Ld mB 22 49 48 46 4198349855 1010156888 463869209 := ld1 okB (by decide) (by decide) NB22a ot0.2 cB22
end P512E
