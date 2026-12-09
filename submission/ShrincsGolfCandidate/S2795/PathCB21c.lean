import ShrincsGolfCandidate.S2795.PathCB21a
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def MB21 : List (List (List ℕ)) := ck3% 21 16100 (midW mB 21 6 LB21 (pk3b 21 16100))
theorem MB21c : midW mB 21 6 LB21 (fun R => bN (eq3 R MB21)) = 1 := by decide +kernel
theorem MB21a : At2w mB 21 MB21 := midW_lit (j := 6) (n := 6) (V := LB21) okB (by decide) (Eq.refl 12) LB21a MB21c
end P512E
