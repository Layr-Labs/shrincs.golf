import ShrincsGolfCandidate.S2795.PathCB23d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB23 : run0 1 313 171 50 23 OP02 ON02 NB23 (cmp mB 23 49 48 46 6805352978 1640689730 761936948) = 1 := by decide +kernel
theorem ldB23 : Ld mB 23 49 48 46 6805352978 1640689730 761936948 := ld1 okB (by decide) (by decide) NB23a ot0.2 cB23
end P512E
