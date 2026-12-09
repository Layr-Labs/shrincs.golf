import ShrincsGolfCandidate.S2795.PathCA27e
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA27 : run0 0 288 146 50 27 OP01 ON01 NA27 (cmp mA 27 49 48 46 48357257976 6866682943 1282560133) = 1 := by decide +kernel
theorem ldA27 : Ld mA 27 49 48 46 48357257976 6866682943 1282560133 := ld1 okA (by decide) (by decide) NA27a ot0.1 cA27
end P512E
