import ShrincsGolfCandidate.Match.CodeWP28a2
/-! Path tables, weighted middle code: load 28, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def MA28 : List (List (List ℕ)) := ck3W% 28 14500 (midW mA 28 3 LA28f (pk3b 28 14500))
theorem MA28c : midW mA 28 3 LA28f (fun R => bN (eq3 R MA28)) = 1 := by decide +kernel
theorem MA28a : At2w mA 28 MA28 := midW_lit (j := 9) (n := 3) (V := LA28f) okA (by decide) (Eq.refl 12) LA28fa MA28c
end PWE
