import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 22, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA22 : List (List (List ℕ)) := ck3W% 22 12600 (midP mA 22 6 (P512.init 22 mA.T) (pk3b 22 12600))
theorem LA22c : midP mA 22 6 (P512.init 22 mA.T) (fun R => bN (eq3 R LA22)) = 1 := by decide +kernel
theorem LA22a : At2 mA 22 6 LA22 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 22 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA22c
noncomputable def MA22 : List (List (List ℕ)) := ck3W% 22 14500 (midW mA 22 6 LA22 (pk3b 22 14500))
theorem MA22c : midW mA 22 6 LA22 (fun R => bN (eq3 R MA22)) = 1 := by decide +kernel
theorem MA22a : At2w mA 22 MA22 := midW_lit (j := 6) (n := 6) (V := LA22) okA (by decide) (Eq.refl 12) LA22a MA22c
noncomputable def NA22 : List (List (List ℕ)) := ck3W% 22 14500 (run1 0 288 146 50 22 OP11 ON11 MA22 (pk3b 22 14500))
theorem NA22c : run1 0 288 146 50 22 OP11 ON11 MA22 (fun R => bN (eq3 R NA22)) = 1 := by decide +kernel
theorem NA22a : At1 mA 22 NA22 := r1_lit (V := MA22) okA (by decide) MA22a ot1.1 NA22c
theorem cA22 : run0 0 288 146 50 22 OP01 ON01 NA22 (cmp mA 22 50 48 47 3864673530 424718881 87504005) = 1 := by decide +kernel
theorem ldA22 : Ld mA 22 50 48 47 3864673530 424718881 87504005 := ld1 okA (by decide) (by decide) NA22a ot0.1 cA22
end PWE
