import ShrincsGolfCandidate.Match.CodeWP28b0
/-! Path tables, weighted middle code: load 28, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB28b : List (List (List ℕ)) := ck3W% 28 14100 (midP mB 28 3 LB28 (pk3b 28 14100))
theorem LB28bc : midP mB 28 3 LB28 (fun R => bN (eq3 R LB28b)) = 1 := by decide +kernel
theorem LB28ba : At2 mB 28 6 LB28b := mid_lit (j := 3) (n := 3) (i := 6) (V := LB28) okB (by decide) (Eq.refl 6) (by decide) LB28a LB28bc
end PWE
