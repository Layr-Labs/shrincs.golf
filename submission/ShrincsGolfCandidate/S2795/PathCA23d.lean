import ShrincsGolfCandidate.S2795.PathCA23c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NA23 : List (List (List ℕ)) := ck3% 23 14500 (run1 0 288 146 50 23 OP11 ON11 MA23 (pk3b 23 14500))
theorem NA23c : run1 0 288 146 50 23 OP11 ON11 MA23 (fun R => bN (eq3 R NA23)) = 1 := by decide +kernel
theorem NA23a : At1 mA 23 NA23 := r1_lit (V := MA23) okA (by decide) MA23a ot1.1 NA23c
end P512E
