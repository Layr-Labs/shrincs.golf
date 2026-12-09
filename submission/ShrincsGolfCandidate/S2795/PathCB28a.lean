import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 28, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LB28 : List (List (List ℕ)) := ck3% 28 14100 (midP mB 28 5 (P512.init 28 mB.T) (pk3b 28 14100))
theorem LB28c : midP mB 28 5 (P512.init 28 mB.T) (fun R => bN (eq3 R LB28)) = 1 := by decide +kernel
theorem LB28a : At2 mB 28 5 LB28 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 28 mB.T)) okB (by decide) (Eq.refl 5) (by decide) (at2_0 okB) LB28c
noncomputable def LB28b : List (List (List ℕ)) := ck3% 28 14100 (midP mB 28 4 LB28 (pk3b 28 14100))
theorem LB28bc : midP mB 28 4 LB28 (fun R => bN (eq3 R LB28b)) = 1 := by decide +kernel
theorem LB28ba : At2 mB 28 9 LB28b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB28) okB (by decide) (Eq.refl 9) (by decide) LB28a LB28bc
end P512E
