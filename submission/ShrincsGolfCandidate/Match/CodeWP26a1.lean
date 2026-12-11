import ShrincsGolfCandidate.Match.CodeWP26a0
/-! Path tables, weighted middle code: load 26, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA26b : List (List (List ℕ)) := ck3W% 26 12600 (midP mA 26 4 LA26 (pk3b 26 12600))
theorem LA26bc : midP mA 26 4 LA26 (fun R => bN (eq3 R LA26b)) = 1 := by decide +kernel
theorem LA26ba : At2 mA 26 9 LA26b := mid_lit (j := 5) (n := 4) (i := 9) (V := LA26) okA (by decide) (Eq.refl 9) (by decide) LA26a LA26bc
end PWE
