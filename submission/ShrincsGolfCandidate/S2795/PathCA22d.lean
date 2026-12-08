import ShrincsGolfCandidate.S2795.PathCA22c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NA22 : List (List (List ℕ)) := ck3% 22 14500 (run1 0 288 146 50 22 OP11 ON11 MA22 (pk3b 22 14500))
theorem NA22c : run1 0 288 146 50 22 OP11 ON11 MA22 (fun R => bN (eq3 R NA22)) = 1 := by decide +kernel
theorem NA22a : At1 mA 22 NA22 := r1_lit (V := MA22) okA (by decide) MA22a ot1.1 NA22c
end P512E
