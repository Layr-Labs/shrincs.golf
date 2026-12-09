import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 26, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LA26 : List (List (List ℕ)) := ck3% 26 12600 (midP mA 26 5 (P512.init 26 mA.T) (pk3b 26 12600))
theorem LA26c : midP mA 26 5 (P512.init 26 mA.T) (fun R => bN (eq3 R LA26)) = 1 := by decide +kernel
theorem LA26a : At2 mA 26 5 LA26 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 26 mA.T)) okA (by decide) (Eq.refl 5) (by decide) (at2_0 okA) LA26c
noncomputable def LA26b : List (List (List ℕ)) := ck3% 26 12600 (midP mA 26 4 LA26 (pk3b 26 12600))
theorem LA26bc : midP mA 26 4 LA26 (fun R => bN (eq3 R LA26b)) = 1 := by decide +kernel
theorem LA26ba : At2 mA 26 9 LA26b := mid_lit (j := 5) (n := 4) (i := 9) (V := LA26) okA (by decide) (Eq.refl 9) (by decide) LA26a LA26bc
noncomputable def MA26 : List (List (List ℕ)) := ck3% 26 14500 (midW mA 26 3 LA26b (pk3b 26 14500))
theorem MA26c : midW mA 26 3 LA26b (fun R => bN (eq3 R MA26)) = 1 := by decide +kernel
theorem MA26a : At2w mA 26 MA26 := midW_lit (j := 9) (n := 3) (V := LA26b) okA (by decide) (Eq.refl 12) LA26ba MA26c
end P512E
