import ShrincsGolfCandidate.S2795.PathCA28e
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA28 : run0 0 288 146 50 28 OP01 ON01 NA28 (cmp mA 28 49 48 46 76182336329 10851137171 2051147419) = 1 := by decide +kernel
theorem ldA28 : Ld mA 28 49 48 46 76182336329 10851137171 2051147419 := ld1 okA (by decide) (by decide) NA28a ot0.1 cA28
end P512E
