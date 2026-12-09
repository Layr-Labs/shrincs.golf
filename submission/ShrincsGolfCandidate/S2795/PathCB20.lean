import ShrincsGolfCandidate.S2795.PathCB20d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB20 : run0 1 313 171 50 20 OP02 ON02 NB20 (cmp mB 20 49 48 46 1531845496 367634384 165008685) = 1 := by decide +kernel
theorem ldB20 : Ld mB 20 49 48 46 1531845496 367634384 165008685 := ld1 okB (by decide) (by decide) NB20a ot0.2 cB20
end P512E
