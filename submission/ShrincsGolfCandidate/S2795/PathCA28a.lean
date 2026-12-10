import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 28, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LA28 : List (List (List ℕ)) := ck3% 28 12600 (midP mA 28 5 (P512.init 28 mA.T) (pk3b 28 12600))
theorem LA28c : midP mA 28 5 (P512.init 28 mA.T) (fun R => bN (eq3 R LA28)) = 1 := by decide +kernel
theorem LA28a : At2 mA 28 5 LA28 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 28 mA.T)) okA (by decide) (Eq.refl 5) (by decide) (at2_0 okA) LA28c
noncomputable def LA28b : List (List (List ℕ)) := ck3% 28 12600 (midP mA 28 4 LA28 (pk3b 28 12600))
theorem LA28bc : midP mA 28 4 LA28 (fun R => bN (eq3 R LA28b)) = 1 := by decide +kernel
theorem LA28ba : At2 mA 28 9 LA28b := mid_lit (j := 5) (n := 4) (i := 9) (V := LA28) okA (by decide) (Eq.refl 9) (by decide) LA28a LA28bc
end P512E
