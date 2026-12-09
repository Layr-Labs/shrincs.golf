import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 27, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LA27 : List (List (List ℕ)) := ck3% 27 12600 (midP mA 27 5 (P512.init 27 mA.T) (pk3b 27 12600))
theorem LA27c : midP mA 27 5 (P512.init 27 mA.T) (fun R => bN (eq3 R LA27)) = 1 := by decide +kernel
theorem LA27a : At2 mA 27 5 LA27 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 27 mA.T)) okA (by decide) (Eq.refl 5) (by decide) (at2_0 okA) LA27c
noncomputable def LA27b : List (List (List ℕ)) := ck3% 27 12600 (midP mA 27 4 LA27 (pk3b 27 12600))
theorem LA27bc : midP mA 27 4 LA27 (fun R => bN (eq3 R LA27b)) = 1 := by decide +kernel
theorem LA27ba : At2 mA 27 9 LA27b := mid_lit (j := 5) (n := 4) (i := 9) (V := LA27) okA (by decide) (Eq.refl 9) (by decide) LA27a LA27bc
noncomputable def MA27 : List (List (List ℕ)) := ck3% 27 14500 (midW mA 27 3 LA27b (pk3b 27 14500))
theorem MA27c : midW mA 27 3 LA27b (fun R => bN (eq3 R MA27)) = 1 := by decide +kernel
theorem MA27a : At2w mA 27 MA27 := midW_lit (j := 9) (n := 3) (V := LA27b) okA (by decide) (Eq.refl 12) LA27ba MA27c
end P512E
