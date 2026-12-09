import ShrincsGolfCandidate.S2795.PathCA23d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA23 : run0 0 288 146 50 23 OP01 ON01 NA23 (cmp mA 23 49 48 46 6988527257 981834988 174385536) = 1 := by decide +kernel
theorem ldA23 : Ld mA 23 49 48 46 6988527257 981834988 174385536 := ld1 okA (by decide) (by decide) NA23a ot0.1 cA23
end P512E
