import ShrincsGolfCandidate.S2795.PathCB25a
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LB25b : List (List (List ℕ)) := ck3% 25 14100 (midP mB 25 4 LB25 (pk3b 25 14100))
theorem LB25bc : midP mB 25 4 LB25 (fun R => bN (eq3 R LB25b)) = 1 := by decide +kernel
theorem LB25ba : At2 mB 25 9 LB25b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB25) okB (by decide) (Eq.refl 9) (by decide) LB25a LB25bc
end P512E
