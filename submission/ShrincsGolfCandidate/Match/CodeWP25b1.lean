import ShrincsGolfCandidate.Match.CodeWP25b0
/-! Path tables, weighted middle code: load 25, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def MB25 : List (List (List ℕ)) := ck3W% 25 16100 (midW mB 25 3 LB25b (pk3b 25 16100))
theorem MB25c : midW mB 25 3 LB25b (fun R => bN (eq3 R MB25)) = 1 := by decide +kernel
theorem MB25a : At2w mB 25 MB25 := midW_lit (j := 9) (n := 3) (V := LB25b) okB (by decide) (Eq.refl 12) LB25ba MB25c
end PWE
