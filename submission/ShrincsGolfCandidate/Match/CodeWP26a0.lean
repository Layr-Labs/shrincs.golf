import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 26, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA26 : List (List (List ℕ)) := ck3W% 26 12600 (midP mA 26 5 (P512.init 26 mA.T) (pk3b 26 12600))
theorem LA26c : midP mA 26 5 (P512.init 26 mA.T) (fun R => bN (eq3 R LA26)) = 1 := by decide +kernel
theorem LA26a : At2 mA 26 5 LA26 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 26 mA.T)) okA (by decide) (Eq.refl 5) (by decide) (at2_0 okA) LA26c
end PWE
