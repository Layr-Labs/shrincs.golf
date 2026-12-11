import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 21, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA21 : List (List (List ℕ)) := ck3W% 21 12600 (midP mA 21 6 (P512.init 21 mA.T) (pk3b 21 12600))
theorem LA21c : midP mA 21 6 (P512.init 21 mA.T) (fun R => bN (eq3 R LA21)) = 1 := by decide +kernel
theorem LA21a : At2 mA 21 6 LA21 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 21 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA21c
noncomputable def MA21 : List (List (List ℕ)) := ck3W% 21 14500 (midW mA 21 6 LA21 (pk3b 21 14500))
theorem MA21c : midW mA 21 6 LA21 (fun R => bN (eq3 R MA21)) = 1 := by decide +kernel
theorem MA21a : At2w mA 21 MA21 := midW_lit (j := 6) (n := 6) (V := LA21) okA (by decide) (Eq.refl 12) LA21a MA21c
noncomputable def NA21 : List (List (List ℕ)) := ck3W% 21 14500 (run1 0 288 146 50 21 OP11 ON11 MA21 (pk3b 21 14500))
theorem NA21c : run1 0 288 146 50 21 OP11 ON11 MA21 (fun R => bN (eq3 R NA21)) = 1 := by decide +kernel
theorem NA21a : At1 mA 21 NA21 := r1_lit (V := MA21) okA (by decide) MA21a ot1.1 NA21c
theorem cA21 : run0 0 288 146 50 21 OP01 ON01 NA21 (cmp mA 21 50 48 47 1808526055 194006559 39508744) = 1 := by decide +kernel
theorem ldA21 : Ld mA 21 50 48 47 1808526055 194006559 39508744 := ld1 okA (by decide) (by decide) NA21a ot0.1 cA21
end PWE
