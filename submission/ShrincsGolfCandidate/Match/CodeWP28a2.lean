import ShrincsGolfCandidate.Match.CodeWP28a1
/-! Path tables, weighted middle code: load 28, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA28f : List (List (List ℕ)) := ck3W% 28 12600 (midP mA 28 3 LA28b (pk3b 28 12600))
theorem LA28fc : midP mA 28 3 LA28b (fun R => bN (eq3 R LA28f)) = 1 := by decide +kernel
theorem LA28fa : At2 mA 28 9 LA28f := mid_lit (j := 6) (n := 3) (i := 9) (V := LA28b) okA (by decide) (Eq.refl 9) (by decide) LA28ba LA28fc
end PWE
