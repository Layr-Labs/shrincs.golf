import ShrincsGolfCandidate.S2795.PathCB20a
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def MB20 : List (List (List ℕ)) := ck3% 20 16100 (midW mB 20 6 LB20 (pk3b 20 16100))
theorem MB20c : midW mB 20 6 LB20 (fun R => bN (eq3 R MB20)) = 1 := by decide +kernel
theorem MB20a : At2w mB 20 MB20 := midW_lit (j := 6) (n := 6) (V := LB20) okB (by decide) (Eq.refl 12) LB20a MB20c
end P512E
