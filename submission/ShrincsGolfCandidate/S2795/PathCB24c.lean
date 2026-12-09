import ShrincsGolfCandidate.S2795.PathCB24a
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def MB24 : List (List (List ℕ)) := ck3% 24 16100 (midW mB 24 6 LB24 (pk3b 24 16100))
theorem MB24c : midW mB 24 6 LB24 (fun R => bN (eq3 R MB24)) = 1 := by decide +kernel
theorem MB24a : At2w mB 24 MB24 := midW_lit (j := 6) (n := 6) (V := LB24) okB (by decide) (Eq.refl 12) LB24a MB24c
end P512E
