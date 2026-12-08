import ShrincsGolfCandidate.S2795.PathCB26b
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def MB26 : List (List (List ℕ)) := ck3% 26 16100 (midW mB 26 3 LB26b (pk3b 26 16100))
theorem MB26c : midW mB 26 3 LB26b (fun R => bN (eq3 R MB26)) = 1 := by decide +kernel
theorem MB26a : At2w mB 26 MB26 := midW_lit (j := 9) (n := 3) (V := LB26b) okB (by decide) (Eq.refl 12) LB26ba MB26c
end P512E
