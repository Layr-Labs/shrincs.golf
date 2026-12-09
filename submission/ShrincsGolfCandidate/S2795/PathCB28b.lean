import ShrincsGolfCandidate.S2795.PathCB28a
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LB28b : List (List (List ℕ)) := ck3% 28 14100 (midP mB 28 4 LB28 (pk3b 28 14100))
theorem LB28bc : midP mB 28 4 LB28 (fun R => bN (eq3 R LB28b)) = 1 := by decide +kernel
theorem LB28ba : At2 mB 28 9 LB28b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB28) okB (by decide) (Eq.refl 9) (by decide) LB28a LB28bc
end P512E
