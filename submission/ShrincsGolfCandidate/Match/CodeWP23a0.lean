import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 23, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA23 : List (List (List ℕ)) := ck3W% 23 12600 (midP mA 23 6 (P512.init 23 mA.T) (pk3b 23 12600))
theorem LA23c : midP mA 23 6 (P512.init 23 mA.T) (fun R => bN (eq3 R LA23)) = 1 := by decide +kernel
theorem LA23a : At2 mA 23 6 LA23 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 23 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA23c
end PWE
