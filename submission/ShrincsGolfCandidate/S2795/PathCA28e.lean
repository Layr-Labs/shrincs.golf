import ShrincsGolfCandidate.S2795.PathCA28d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem NA28c : run1 0 288 146 50 28 OP11 ON11 MA28 (fun R => bN (eq3 R NA28)) = 1 := by decide +kernel
theorem NA28a : At1 mA 28 NA28 := r1_lit (V := MA28) okA (by decide) MA28a ot1.1 NA28c
end P512E
