import ShrincsGolfCandidate.Match.CodeWP26b1
/-! Path tables, weighted middle code: load 26, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def MB26 : List (List (List ℕ)) := ck3W% 26 16100 (midW mB 26 3 LB26b (pk3b 26 16100))
theorem MB26c : midW mB 26 3 LB26b (fun R => bN (eq3 R MB26)) = 1 := by decide +kernel
theorem MB26a : At2w mB 26 MB26 := midW_lit (j := 9) (n := 3) (V := LB26b) okB (by decide) (Eq.refl 12) LB26ba MB26c
end PWE
