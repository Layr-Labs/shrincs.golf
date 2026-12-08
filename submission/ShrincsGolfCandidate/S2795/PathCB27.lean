import ShrincsGolfCandidate.S2795.PathCB27e
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cB27 : run0 1 313 171 50 27 OP02 ON02 NB27 (cmp mB 27 49 48 46 41550101729 10134063748 4918591603) = 1 := by decide +kernel
theorem ldB27 : Ld mB 27 49 48 46 41550101729 10134063748 4918591603 := ld1 okB (by decide) (by decide) NB27a ot0.2 cB27
end P512E
