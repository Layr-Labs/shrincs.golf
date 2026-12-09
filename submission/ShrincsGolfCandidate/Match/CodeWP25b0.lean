import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 25, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB25 : List (List (List ℕ)) := ck3W% 25 14100 (midP mB 25 5 (P512.init 25 mB.T) (pk3b 25 14100))
theorem LB25c : midP mB 25 5 (P512.init 25 mB.T) (fun R => bN (eq3 R LB25)) = 1 := by decide +kernel
theorem LB25a : At2 mB 25 5 LB25 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 25 mB.T)) okB (by decide) (Eq.refl 5) (by decide) (at2_0 okB) LB25c
noncomputable def LB25b : List (List (List ℕ)) := ck3W% 25 14100 (midP mB 25 4 LB25 (pk3b 25 14100))
theorem LB25bc : midP mB 25 4 LB25 (fun R => bN (eq3 R LB25b)) = 1 := by decide +kernel
theorem LB25ba : At2 mB 25 9 LB25b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB25) okB (by decide) (Eq.refl 9) (by decide) LB25a LB25bc
end PWE
