import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 26, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LB26 : List (List (List ℕ)) := ck3% 26 14100 (midP mB 26 5 (P512.init 26 mB.T) (pk3b 26 14100))
theorem LB26c : midP mB 26 5 (P512.init 26 mB.T) (fun R => bN (eq3 R LB26)) = 1 := by decide +kernel
theorem LB26a : At2 mB 26 5 LB26 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 26 mB.T)) okB (by decide) (Eq.refl 5) (by decide) (at2_0 okB) LB26c
noncomputable def LB26b : List (List (List ℕ)) := ck3% 26 14100 (midP mB 26 4 LB26 (pk3b 26 14100))
theorem LB26bc : midP mB 26 4 LB26 (fun R => bN (eq3 R LB26b)) = 1 := by decide +kernel
theorem LB26ba : At2 mB 26 9 LB26b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB26) okB (by decide) (Eq.refl 9) (by decide) LB26a LB26bc
noncomputable def MB26 : List (List (List ℕ)) := ck3% 26 16100 (midW mB 26 3 LB26b (pk3b 26 16100))
theorem MB26c : midW mB 26 3 LB26b (fun R => bN (eq3 R MB26)) = 1 := by decide +kernel
theorem MB26a : At2w mB 26 MB26 := midW_lit (j := 9) (n := 3) (V := LB26b) okB (by decide) (Eq.refl 12) LB26ba MB26c
end P512E
