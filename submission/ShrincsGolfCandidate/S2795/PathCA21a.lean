import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LA21 : List (List (List ℕ)) := ck3% 21 12600 (midP mA 21 6 (P512.init 21 mA.T) (pk3b 21 12600))
theorem LA21c : midP mA 21 6 (P512.init 21 mA.T) (fun R => bN (eq3 R LA21)) = 1 := by decide +kernel
theorem LA21a : At2 mA 21 6 LA21 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 21 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA21c
end P512E
