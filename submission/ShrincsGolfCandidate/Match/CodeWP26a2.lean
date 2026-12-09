import ShrincsGolfCandidate.Match.CodeWP26a1
/-! Path tables, weighted middle code: load 26, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def MA26 : List (List (List ℕ)) := ck3W% 26 14500 (midW mA 26 3 LA26b (pk3b 26 14500))
theorem MA26c : midW mA 26 3 LA26b (fun R => bN (eq3 R MA26)) = 1 := by decide +kernel
theorem MA26a : At2w mA 26 MA26 := midW_lit (j := 9) (n := 3) (V := LA26b) okA (by decide) (Eq.refl 12) LA26ba MA26c
end PWE
