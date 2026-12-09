import ShrincsGolfCandidate.S2795.PathCB28d
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
theorem NB28c : run1 1 313 171 50 28 OP12 ON12 MB28 (fun R => bN (eq3 R NB28)) = 1 := by decide +kernel
theorem NB28a : At1 mB 28 NB28 := r1_lit (V := MB28) okB (by decide) MB28a ot1.2 NB28c
end P512E
