import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 25, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LA25 : List (List (List ℕ)) := ck3% 25 12600 (midP mA 25 5 (P512.init 25 mA.T) (pk3b 25 12600))
theorem LA25c : midP mA 25 5 (P512.init 25 mA.T) (fun R => bN (eq3 R LA25)) = 1 := by decide +kernel
theorem LA25a : At2 mA 25 5 LA25 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 25 mA.T)) okA (by decide) (Eq.refl 5) (by decide) (at2_0 okA) LA25c
noncomputable def LA25b : List (List (List ℕ)) := ck3% 25 12600 (midP mA 25 4 LA25 (pk3b 25 12600))
theorem LA25bc : midP mA 25 4 LA25 (fun R => bN (eq3 R LA25b)) = 1 := by decide +kernel
theorem LA25ba : At2 mA 25 9 LA25b := mid_lit (j := 5) (n := 4) (i := 9) (V := LA25) okA (by decide) (Eq.refl 9) (by decide) LA25a LA25bc
noncomputable def MA25 : List (List (List ℕ)) := ck3% 25 14500 (midW mA 25 3 LA25b (pk3b 25 14500))
theorem MA25c : midW mA 25 3 LA25b (fun R => bN (eq3 R MA25)) = 1 := by decide +kernel
theorem MA25a : At2w mA 25 MA25 := midW_lit (j := 9) (n := 3) (V := LA25b) okA (by decide) (Eq.refl 12) LA25ba MA25c
noncomputable def NA25 : List (List (List ℕ)) := ck3% 25 14500 (run1 0 288 146 50 25 OP11 ON11 MA25 (pk3b 25 14500))
theorem NA25c : run1 0 288 146 50 25 OP11 ON11 MA25 (fun R => bN (eq3 R NA25)) = 1 := by decide +kernel
theorem NA25a : At1 mA 25 NA25 := r1_lit (V := MA25) okA (by decide) MA25a ot1.1 NA25c
theorem cA25 : run0 0 288 146 50 25 OP01 ON01 NA25 (cmp mA 25 48 47 45 18132033603 2477751277 429039215) = 1 := by decide +kernel
theorem ldA25 : Ld mA 25 48 47 45 18132033603 2477751277 429039215 := ld1 okA (by decide) (by decide) NA25a ot0.1 cA25
end P512E
