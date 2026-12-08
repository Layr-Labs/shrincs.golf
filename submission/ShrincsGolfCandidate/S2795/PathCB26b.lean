import ShrincsGolfCandidate.S2795.PathCB26a
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LB26b : List (List (List ℕ)) := ck3% 26 14100 (midP mB 26 4 LB26 (pk3b 26 14100))
theorem LB26bc : midP mB 26 4 LB26 (fun R => bN (eq3 R LB26b)) = 1 := by decide +kernel
theorem LB26ba : At2 mB 26 9 LB26b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB26) okB (by decide) (Eq.refl 9) (by decide) LB26a LB26bc
end P512E
