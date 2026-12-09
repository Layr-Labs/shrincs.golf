import ShrincsGolfCandidate.S2795.PathCA26d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem NA26c : run1 0 288 146 50 26 OP11 ON11 MA26 (fun R => bN (eq3 R NA26)) = 1 := by decide +kernel
theorem NA26a : At1 mA 26 NA26 := r1_lit (V := MA26) okA (by decide) MA26a ot1.1 NA26c
end P512E
