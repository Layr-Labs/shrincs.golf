import ShrincsGolfCandidate.Match.CodeWP25a0
/-! Path tables, weighted middle code: load 25, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def MA25 : List (List (List ℕ)) := ck3W% 25 14500 (midW mA 25 3 LA25b (pk3b 25 14500))
theorem MA25c : midW mA 25 3 LA25b (fun R => bN (eq3 R MA25)) = 1 := by decide +kernel
theorem MA25a : At2w mA 25 MA25 := midW_lit (j := 9) (n := 3) (V := LA25b) okA (by decide) (Eq.refl 12) LA25ba MA25c
end PWE
