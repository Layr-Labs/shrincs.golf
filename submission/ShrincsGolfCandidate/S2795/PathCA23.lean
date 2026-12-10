import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
/-! Path tables: load 23, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def LA23 : List (List (List ℕ)) := ck3% 23 12600 (midP mA 23 6 (P512.init 23 mA.T) (pk3b 23 12600))
theorem LA23c : midP mA 23 6 (P512.init 23 mA.T) (fun R => bN (eq3 R LA23)) = 1 := by decide +kernel
theorem LA23a : At2 mA 23 6 LA23 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 23 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA23c
noncomputable def MA23 : List (List (List ℕ)) := ck3% 23 14500 (midW mA 23 6 LA23 (pk3b 23 14500))
theorem MA23c : midW mA 23 6 LA23 (fun R => bN (eq3 R MA23)) = 1 := by decide +kernel
theorem MA23a : At2w mA 23 MA23 := midW_lit (j := 6) (n := 6) (V := LA23) okA (by decide) (Eq.refl 12) LA23a MA23c
noncomputable def NA23 : List (List (List ℕ)) := ck3% 23 14500 (run1 0 288 146 50 23 OP11 ON11 MA23 (pk3b 23 14500))
theorem NA23c : run1 0 288 146 50 23 OP11 ON11 MA23 (fun R => bN (eq3 R NA23)) = 1 := by decide +kernel
theorem NA23a : At1 mA 23 NA23 := r1_lit (V := MA23) okA (by decide) MA23a ot1.1 NA23c
theorem cA23 : run0 0 288 146 50 23 OP01 ON01 NA23 (cmp mA 23 48 47 45 6614996487 899320593 151614874) = 1 := by decide +kernel
theorem ldA23 : Ld mA 23 48 47 45 6614996487 899320593 151614874 := ld1 okA (by decide) (by decide) NA23a ot0.1 cA23
end P512E
