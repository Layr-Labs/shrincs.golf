import ShrincsGolfCandidate.Match.CodeWP28a0
/-! Path tables, weighted middle code: load 28, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA28b : List (List (List ℕ)) := ck3W% 28 12600 (midP mA 28 3 LA28 (pk3b 28 12600))
theorem LA28bc : midP mA 28 3 LA28 (fun R => bN (eq3 R LA28b)) = 1 := by decide +kernel
theorem LA28ba : At2 mA 28 6 LA28b := mid_lit (j := 3) (n := 3) (i := 6) (V := LA28) okA (by decide) (Eq.refl 6) (by decide) LA28a LA28bc
end PWE
