import ShrincsGolfCandidate.Match.CodeWP26b0
/-! Path tables, weighted middle code: load 26, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB26b : List (List (List ℕ)) := ck3W% 26 14100 (midP mB 26 4 LB26 (pk3b 26 14100))
theorem LB26bc : midP mB 26 4 LB26 (fun R => bN (eq3 R LB26b)) = 1 := by decide +kernel
theorem LB26ba : At2 mB 26 9 LB26b := mid_lit (j := 5) (n := 4) (i := 9) (V := LB26) okB (by decide) (Eq.refl 9) (by decide) LB26a LB26bc
end PWE
