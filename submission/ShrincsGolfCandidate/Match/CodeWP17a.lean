import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: loads 17 and 18, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA17 : List (List (List ℕ)) := ck3W% 17 12600 (midP mA 17 6 (P512.init 17 mA.T) (pk3b 17 12600))
theorem LA17c : midP mA 17 6 (P512.init 17 mA.T) (fun R => bN (eq3 R LA17)) = 1 := by decide +kernel
theorem LA17a : At2 mA 17 6 LA17 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 17 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA17c
noncomputable def MA17 : List (List (List ℕ)) := ck3W% 17 14500 (midW mA 17 6 LA17 (pk3b 17 14500))
theorem MA17c : midW mA 17 6 LA17 (fun R => bN (eq3 R MA17)) = 1 := by decide +kernel
theorem MA17a : At2w mA 17 MA17 := midW_lit (j := 6) (n := 6) (V := LA17) okA (by decide) (Eq.refl 12) LA17a MA17c
noncomputable def NA17 : List (List (List ℕ)) := ck3W% 17 14500 (run1 0 288 146 50 17 OP11 ON11 MA17 (pk3b 17 14500))
theorem NA17c : run1 0 288 146 50 17 OP11 ON11 MA17 (fun R => bN (eq3 R NA17)) = 1 := by decide +kernel
theorem NA17a : At1 mA 17 NA17 := r1_lit (V := MA17) okA (by decide) MA17a ot1.1 NA17c
theorem cA17 : run0 0 288 146 50 17 OP01 ON01 NA17 (cmp mA 17 50 48 47 169051675 17706303 3445016) = 1 := by decide +kernel
theorem ldA17 : Ld mA 17 50 48 47 169051675 17706303 3445016 := ld1 okA (by decide) (by decide) NA17a ot0.1 cA17
noncomputable def LA18 : List (List (List ℕ)) := ck3W% 18 12600 (midP mA 18 6 (P512.init 18 mA.T) (pk3b 18 12600))
theorem LA18c : midP mA 18 6 (P512.init 18 mA.T) (fun R => bN (eq3 R LA18)) = 1 := by decide +kernel
theorem LA18a : At2 mA 18 6 LA18 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 18 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA18c
noncomputable def MA18 : List (List (List ℕ)) := ck3W% 18 14500 (midW mA 18 6 LA18 (pk3b 18 14500))
theorem MA18c : midW mA 18 6 LA18 (fun R => bN (eq3 R MA18)) = 1 := by decide +kernel
theorem MA18a : At2w mA 18 MA18 := midW_lit (j := 6) (n := 6) (V := LA18) okA (by decide) (Eq.refl 12) LA18a MA18c
noncomputable def NA18 : List (List (List ℕ)) := ck3W% 18 14500 (run1 0 288 146 50 18 OP11 ON11 MA18 (pk3b 18 14500))
theorem NA18c : run1 0 288 146 50 18 OP11 ON11 MA18 (fun R => bN (eq3 R NA18)) = 1 := by decide +kernel
theorem NA18a : At1 mA 18 NA18 := r1_lit (V := MA18) okA (by decide) MA18a ot1.1 NA18c
theorem cA18 : run0 0 288 146 50 18 OP01 ON01 NA18 (cmp mA 18 50 48 47 314867306 33170864 6531371) = 1 := by decide +kernel
theorem ldA18 : Ld mA 18 50 48 47 314867306 33170864 6531371 := ld1 okA (by decide) (by decide) NA18a ot0.1 cA18
end PWE
