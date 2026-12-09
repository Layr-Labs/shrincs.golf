import ShrincsGolfCandidate.S2795.PathCB20c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NB20 : List (List (List ℕ)) := ck3% 20 16100 (run1 1 313 171 50 20 OP12 ON12 MB20 (pk3b 20 16100))
theorem NB20c : run1 1 313 171 50 20 OP12 ON12 MB20 (fun R => bN (eq3 R NB20)) = 1 := by decide +kernel
theorem NB20a : At1 mB 20 NB20 := r1_lit (V := MB20) okB (by decide) MB20a ot1.2 NB20c
end P512E
