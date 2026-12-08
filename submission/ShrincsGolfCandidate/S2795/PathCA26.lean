import ShrincsGolfCandidate.S2795.PathCA26e
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA26 : run0 0 288 146 50 26 OP01 ON01 NA26 (cmp mA 26 49 48 46 30359517191 4298370308 793128531) = 1 := by decide +kernel
theorem ldA26 : Ld mA 26 49 48 46 30359517191 4298370308 793128531 := ld1 okA (by decide) (by decide) NA26a ot0.1 cA26
end P512E
