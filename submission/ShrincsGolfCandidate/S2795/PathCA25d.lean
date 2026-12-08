import ShrincsGolfCandidate.S2795.PathCA25c
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def NA25 : List (List (List ℕ)) := ck3% 25 14500 (run1 0 288 146 50 25 OP11 ON11 MA25 (pk3b 25 14500))
theorem NA25c : run1 0 288 146 50 25 OP11 ON11 MA25 (fun R => bN (eq3 R NA25)) = 1 := by decide +kernel
theorem NA25a : At1 mA 25 NA25 := r1_lit (V := MA25) okA (by decide) MA25a ot1.1 NA25c
end P512E
