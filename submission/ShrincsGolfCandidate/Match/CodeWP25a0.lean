import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 25, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA25 : List (List (List ℕ)) := ck3W% 25 12600 (midP mA 25 5 (P512.init 25 mA.T) (pk3b 25 12600))
theorem LA25c : midP mA 25 5 (P512.init 25 mA.T) (fun R => bN (eq3 R LA25)) = 1 := by decide +kernel
theorem LA25a : At2 mA 25 5 LA25 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 25 mA.T)) okA (by decide) (Eq.refl 5) (by decide) (at2_0 okA) LA25c
noncomputable def LA25b : List (List (List ℕ)) := ck3W% 25 12600 (midP mA 25 4 LA25 (pk3b 25 12600))
theorem LA25bc : midP mA 25 4 LA25 (fun R => bN (eq3 R LA25b)) = 1 := by decide +kernel
theorem LA25ba : At2 mA 25 9 LA25b := mid_lit (j := 5) (n := 4) (i := 9) (V := LA25) okA (by decide) (Eq.refl 9) (by decide) LA25a LA25bc
end PWE
