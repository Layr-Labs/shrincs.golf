import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem cA14 : midW mA 14 12 (P512.init 14 mA.T) (fun V => run1 0 288 146 50 14 OP11 ON11 V fun V => run0 0 288 146 50 14 OP01 ON01 V (cmp mA 14 50 48 47 43184752 4998130 995555)) = 1 := by decide +kernel
theorem ldA14 : Ld mA 14 50 48 47 43184752 4998130 995555 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA14
end P512E
