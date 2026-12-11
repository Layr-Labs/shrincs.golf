import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: loads 19 and 20, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LA19 : List (List (List ℕ)) := ck3W% 19 12600 (midP mA 19 6 (P512.init 19 mA.T) (pk3b 19 12600))
theorem LA19c : midP mA 19 6 (P512.init 19 mA.T) (fun R => bN (eq3 R LA19)) = 1 := by decide +kernel
theorem LA19a : At2 mA 19 6 LA19 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 19 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA19c
noncomputable def MA19 : List (List (List ℕ)) := ck3W% 19 14500 (midW mA 19 6 LA19 (pk3b 19 14500))
theorem MA19c : midW mA 19 6 LA19 (fun R => bN (eq3 R MA19)) = 1 := by decide +kernel
theorem MA19a : At2w mA 19 MA19 := midW_lit (j := 6) (n := 6) (V := LA19) okA (by decide) (Eq.refl 12) LA19a MA19c
noncomputable def NA19 : List (List (List ℕ)) := ck3W% 19 14500 (run1 0 288 146 50 19 OP11 ON11 MA19 (pk3b 19 14500))
theorem NA19c : run1 0 288 146 50 19 OP11 ON11 MA19 (fun R => bN (eq3 R NA19)) = 1 := by decide +kernel
theorem NA19a : At1 mA 19 NA19 := r1_lit (V := MA19) okA (by decide) MA19a ot1.1 NA19c
theorem cA19 : run0 0 288 146 50 19 OP01 ON01 NA19 (cmp mA 19 50 48 47 574504304 60882367 12127056) = 1 := by decide +kernel
theorem ldA19 : Ld mA 19 50 48 47 574504304 60882367 12127056 := ld1 okA (by decide) (by decide) NA19a ot0.1 cA19
noncomputable def LA20 : List (List (List ℕ)) := ck3W% 20 12600 (midP mA 20 6 (P512.init 20 mA.T) (pk3b 20 12600))
theorem LA20c : midP mA 20 6 (P512.init 20 mA.T) (fun R => bN (eq3 R LA20)) = 1 := by decide +kernel
theorem LA20a : At2 mA 20 6 LA20 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 20 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA20c
noncomputable def MA20 : List (List (List ℕ)) := ck3W% 20 14500 (midW mA 20 6 LA20 (pk3b 20 14500))
theorem MA20c : midW mA 20 6 LA20 (fun R => bN (eq3 R MA20)) = 1 := by decide +kernel
theorem MA20a : At2w mA 20 MA20 := midW_lit (j := 6) (n := 6) (V := LA20) okA (by decide) (Eq.refl 12) LA20a MA20c
noncomputable def NA20 : List (List (List ℕ)) := ck3W% 20 14500 (run1 0 288 146 50 20 OP11 ON11 MA20 (pk3b 20 14500))
theorem NA20c : run1 0 288 146 50 20 OP11 ON11 MA20 (fun R => bN (eq3 R NA20)) = 1 := by decide +kernel
theorem NA20a : At1 mA 20 NA20 := r1_lit (V := MA20) okA (by decide) MA20a ot1.1 NA20c
theorem cA20 : run0 0 288 146 50 20 OP01 ON01 NA20 (cmp mA 20 50 48 47 1028413756 109644528 22086212) = 1 := by decide +kernel
theorem ldA20 : Ld mA 20 50 48 47 1028413756 109644528 22086212 := ld1 okA (by decide) (by decide) NA20a ot0.1 cA20
end PWE
