import ShrincsGolfCandidate.S2795.PathCB25d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB25 : run0 1 313 171 50 25 OP02 ON02 NB25 (cmp mB 25 49 48 46 17210721969 4170767719 1980435950) = 1 := by decide +kernel
theorem ldB25 : Ld mB 25 49 48 46 17210721969 4170767719 1980435950 := ld1 okB (by decide) (by decide) NB25a ot0.2 cB25
end P512E
