import ShrincsGolfCandidate.S2795.PathCB24c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NB24 : List (List (List ℕ)) := ck3% 24 16100 (run1 1 313 171 50 24 OP12 ON12 MB24 (pk3b 24 16100))
theorem NB24c : run1 1 313 171 50 24 OP12 ON12 MB24 (fun R => bN (eq3 R NB24)) = 1 := by decide +kernel
theorem NB24a : At1 mB 24 NB24 := r1_lit (V := MB24) okB (by decide) MB24a ot1.2 NB24c
end P512E
