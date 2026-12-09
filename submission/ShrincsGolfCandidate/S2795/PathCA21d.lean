import ShrincsGolfCandidate.S2795.PathCA21c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NA21 : List (List (List ℕ)) := ck3% 21 14500 (run1 0 288 146 50 21 OP11 ON11 MA21 (pk3b 21 14500))
theorem NA21c : run1 0 288 146 50 21 OP11 ON11 MA21 (fun R => bN (eq3 R NA21)) = 1 := by decide +kernel
theorem NA21a : At1 mA 21 NA21 := r1_lit (V := MA21) okA (by decide) MA21a ot1.1 NA21c
end P512E
