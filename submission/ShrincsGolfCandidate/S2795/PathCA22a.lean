import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LA22 : List (List (List ℕ)) := ck3% 22 12600 (midP mA 22 6 (P512.init 22 mA.T) (pk3b 22 12600))
theorem LA22c : midP mA 22 6 (P512.init 22 mA.T) (fun R => bN (eq3 R LA22)) = 1 := by decide +kernel
theorem LA22a : At2 mA 22 6 LA22 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 22 mA.T)) okA (by decide) (Eq.refl 6) (by decide) (at2_0 okA) LA22c
end P512E
