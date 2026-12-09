import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 27, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LB27 : List (List (List ℕ)) := ck3% 27 14100 (midP mB 27 5 (P512.init 27 mB.T) (pk3b 27 14100))
theorem LB27c : midP mB 27 5 (P512.init 27 mB.T) (fun R => bN (eq3 R LB27)) = 1 := by decide +kernel
theorem LB27a : At2 mB 27 5 LB27 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 27 mB.T)) okB (by decide) (Eq.refl 5) (by decide) (at2_0 okB) LB27c
noncomputable def LB27b : List (List (List ℕ)) := ck3% 27 14100 (midP mB 27 4 LB27 (pk3b 27 14100))
theorem LB27bc : midP mB 27 4 LB27 (fun R => bN (eq3 R LB27b)) = 1 := by decide +kernel
theorem LB27ba : At2 mB 27 9 LB27b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB27) okB (by decide) (Eq.refl 9) (by decide) LB27a LB27bc
noncomputable def MB27 : List (List (List ℕ)) := ck3% 27 16100 (midW mB 27 3 LB27b (pk3b 27 16100))
theorem MB27c : midW mB 27 3 LB27b (fun R => bN (eq3 R MB27)) = 1 := by decide +kernel
theorem MB27a : At2w mB 27 MB27 := midW_lit (j := 9) (n := 3) (V := LB27b) okB (by decide) (Eq.refl 12) LB27ba MB27c
end P512E
