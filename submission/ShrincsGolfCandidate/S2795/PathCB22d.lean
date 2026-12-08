import ShrincsGolfCandidate.S2795.PathCB22c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NB22 : List (List (List ℕ)) := ck3% 22 16100 (run1 1 313 171 50 22 OP12 ON12 MB22 (pk3b 22 16100))
theorem NB22c : run1 1 313 171 50 22 OP12 ON12 MB22 (fun R => bN (eq3 R NB22)) = 1 := by decide +kernel
theorem NB22a : At1 mB 22 NB22 := r1_lit (V := MB22) okB (by decide) MB22a ot1.2 NB22c
end P512E
