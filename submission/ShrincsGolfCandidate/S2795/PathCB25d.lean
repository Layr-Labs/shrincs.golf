import ShrincsGolfCandidate.S2795.PathCB25c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NB25 : List (List (List ℕ)) := ck3% 25 16100 (run1 1 313 171 50 25 OP12 ON12 MB25 (pk3b 25 16100))
theorem NB25c : run1 1 313 171 50 25 OP12 ON12 MB25 (fun R => bN (eq3 R NB25)) = 1 := by decide +kernel
theorem NB25a : At1 mB 25 NB25 := r1_lit (V := MB25) okB (by decide) MB25a ot1.2 NB25c
end P512E
