import ShrincsGolfCandidate.S2795.PathCA24d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA24 : run0 0 288 146 50 24 OP01 ON01 NA24 (cmp mA 24 49 48 46 11549389547 1626443513 292658037) = 1 := by decide +kernel
theorem ldA24 : Ld mA 24 49 48 46 11549389547 1626443513 292658037 := ld1 okA (by decide) (by decide) NA24a ot0.1 cA24
end P512E
