import ShrincsGolfCandidate.S2795.PathCB21c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NB21 : List (List (List ℕ)) := ck3% 21 16100 (run1 1 313 171 50 21 OP12 ON12 MB21 (pk3b 21 16100))
theorem NB21c : run1 1 313 171 50 21 OP12 ON12 MB21 (fun R => bN (eq3 R NB21)) = 1 := by decide +kernel
theorem NB21a : At1 mB 21 NB21 := r1_lit (V := MB21) okB (by decide) MB21a ot1.2 NB21c
end P512E
