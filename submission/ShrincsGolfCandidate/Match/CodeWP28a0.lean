import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 28, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA28 : List (List (List ℕ)) := ck3W% 28 12600 (midP mA 28 3 (P512.init 28 mA.T) (pk3b 28 12600))
theorem LA28c : midP mA 28 3 (P512.init 28 mA.T) (fun R => bN (eq3 R LA28)) = 1 := by decide +kernel
theorem LA28a : At2 mA 28 3 LA28 := mid_lit (j := 0) (n := 3) (i := 3) (V := (P512.init 28 mA.T)) okA (by decide) (Eq.refl 3) (by decide) (at2_0 okA) LA28c
end PWE
