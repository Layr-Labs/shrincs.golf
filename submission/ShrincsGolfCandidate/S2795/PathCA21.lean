import ShrincsGolfCandidate.S2795.PathCA21d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA21 : run0 0 288 146 50 21 OP01 ON01 NA21 (cmp mA 21 49 48 46 2452910633 343263279 59339946) = 1 := by decide +kernel
theorem ldA21 : Ld mA 21 49 48 46 2452910633 343263279 59339946 := ld1 okA (by decide) (by decide) NA21a ot0.1 cA21
end P512E
