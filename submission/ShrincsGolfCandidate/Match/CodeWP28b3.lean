import ShrincsGolfCandidate.Match.CodeWP28b2
/-! Path tables, weighted middle code: load 28, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def MB28 : List (List (List ℕ)) := ck3W% 28 16100 (midW mB 28 3 LB28f (pk3b 28 16100))
theorem MB28c : midW mB 28 3 LB28f (fun R => bN (eq3 R MB28)) = 1 := by decide +kernel
theorem MB28a : At2w mB 28 MB28 := midW_lit (j := 9) (n := 3) (V := LB28f) okB (by decide) (Eq.refl 12) LB28fa MB28c
end PWE
