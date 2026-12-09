import ShrincsGolfCandidate.Match.CodeWP27a1
/-! Path tables, weighted middle code: load 27, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def MA27 : List (List (List ℕ)) := ck3W% 27 14500 (midW mA 27 3 LA27b (pk3b 27 14500))
theorem MA27c : midW mA 27 3 LA27b (fun R => bN (eq3 R MA27)) = 1 := by decide +kernel
theorem MA27a : At2w mA 27 MA27 := midW_lit (j := 9) (n := 3) (V := LA27b) okA (by decide) (Eq.refl 12) LA27ba MA27c
end PWE
