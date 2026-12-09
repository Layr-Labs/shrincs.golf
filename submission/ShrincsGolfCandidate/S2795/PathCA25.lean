import ShrincsGolfCandidate.S2795.PathCA25d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA25 : run0 0 288 146 50 25 OP01 ON01 NA25 (cmp mA 25 49 48 46 18840397268 2660070545 484767169) = 1 := by decide +kernel
theorem ldA25 : Ld mA 25 49 48 46 18840397268 2660070545 484767169 := ld1 okA (by decide) (by decide) NA25a ot0.1 cA25
end P512E
