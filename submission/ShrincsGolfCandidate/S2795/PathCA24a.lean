import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LA24 : List (List (List ℕ)) := ck3% 24 12600 (midP mA 24 6 (P512.init 24 mA.T) (pk3b 24 12600))
theorem LA24c : midP mA 24 6 (P512.init 24 mA.T) (fun R => bN (eq3 R LA24)) = 1 := by decide +kernel
theorem LA24a : At2 mA 24 6 LA24 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 24 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA24c
end P512E
