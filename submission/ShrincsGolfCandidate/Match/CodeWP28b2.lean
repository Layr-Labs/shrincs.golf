import ShrincsGolfCandidate.Match.CodeWP28b1
/-! Path tables, weighted middle code: load 28, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB28f : List (List (List ℕ)) := ck3W% 28 14100 (midP mB 28 3 LB28b (pk3b 28 14100))
theorem LB28fc : midP mB 28 3 LB28b (fun R => bN (eq3 R LB28f)) = 1 := by decide +kernel
theorem LB28fa : At2 mB 28 9 LB28f := mid_lit (j := 6) (n := 3) (i := 9) (V := LB28b) okB (by decide) (Eq.refl 9) (by decide) LB28ba LB28fc
end PWE
