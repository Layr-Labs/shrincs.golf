import ShrincsGolfCandidate.Match.CodeWP27b0
/-! Path tables, weighted middle code: load 27, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB27b : List (List (List ℕ)) := ck3W% 27 14100 (midP mB 27 4 LB27 (pk3b 27 14100))
theorem LB27bc : midP mB 27 4 LB27 (fun R => bN (eq3 R LB27b)) = 1 := by decide +kernel
theorem LB27ba : At2 mB 27 9 LB27b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB27) okB (by decide) (Eq.refl 9) (by decide) LB27a LB27bc
end PWE
