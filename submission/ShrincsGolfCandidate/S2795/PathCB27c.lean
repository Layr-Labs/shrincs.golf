import ShrincsGolfCandidate.S2795.PathCB27b
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def MB27 : List (List (List ℕ)) := ck3% 27 16100 (midW mB 27 3 LB27b (pk3b 27 16100))
theorem MB27c : midW mB 27 3 LB27b (fun R => bN (eq3 R MB27)) = 1 := by decide +kernel
theorem MB27a : At2w mB 27 MB27 := midW_lit (j := 9) (n := 3) (V := LB27b) okB (by decide) (Eq.refl 12) LB27ba MB27c
end P512E
