import ShrincsGolfCandidate.S2795.PathCA24c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NA24 : List (List (List ℕ)) := ck3% 24 14500 (run1 0 288 146 50 24 OP11 ON11 MA24 (pk3b 24 14500))
theorem NA24c : run1 0 288 146 50 24 OP11 ON11 MA24 (fun R => bN (eq3 R NA24)) = 1 := by decide +kernel
theorem NA24a : At1 mA 24 NA24 := r1_lit (V := MA24) okA (by decide) MA24a ot1.1 NA24c
end P512E
