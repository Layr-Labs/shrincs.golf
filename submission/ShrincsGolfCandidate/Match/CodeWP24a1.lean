import ShrincsGolfCandidate.Match.CodeWP24a0
/-! Path tables, weighted middle code: load 24, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def MA24 : List (List (List ℕ)) := ck3W% 24 14500 (midW mA 24 6 LA24 (pk3b 24 14500))
theorem MA24c : midW mA 24 6 LA24 (fun R => bN (eq3 R MA24)) = 1 := by decide +kernel
theorem MA24a : At2w mA 24 MA24 := midW_lit (j := 6) (n := 6) (V := LA24) okA (by decide) (Eq.refl 12) LA24a MA24c
end PWE
