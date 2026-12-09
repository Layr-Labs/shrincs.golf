import ShrincsGolfCandidate.Match.CodeWP27a0
/-! Path tables, weighted middle code: load 27, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA27b : List (List (List ℕ)) := ck3W% 27 12600 (midP mA 27 4 LA27 (pk3b 27 12600))
theorem LA27bc : midP mA 27 4 LA27 (fun R => bN (eq3 R LA27b)) = 1 := by decide +kernel
theorem LA27ba : At2 mA 27 9 LA27b := mid_lit (j := 5) (n := 4) (i := 9) (V := LA27) okA (by decide) (Eq.refl 9) (by decide) LA27a LA27bc
end PWE
