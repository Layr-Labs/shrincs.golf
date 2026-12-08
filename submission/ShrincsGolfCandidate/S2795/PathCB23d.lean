import ShrincsGolfCandidate.S2795.PathCB23c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NB23 : List (List (List ℕ)) := ck3% 23 16100 (run1 1 313 171 50 23 OP12 ON12 MB23 (pk3b 23 16100))
theorem NB23c : run1 1 313 171 50 23 OP12 ON12 MB23 (fun R => bN (eq3 R NB23)) = 1 := by decide +kernel
theorem NB23a : At1 mB 23 NB23 := r1_lit (V := MB23) okB (by decide) MB23a ot1.2 NB23c
end P512E
