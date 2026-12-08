import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LA25 : List (List (List ℕ)) := ck3% 25 12600 (midP mA 25 5 (P512.init 25 mA.T) (pk3b 25 12600))
theorem LA25c : midP mA 25 5 (P512.init 25 mA.T) (fun R => bN (eq3 R LA25)) = 1 := by decide +kernel
theorem LA25a : At2 mA 25 5 LA25 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 25 mA.T)) okA (by decide) (Eq.refl 5) (by decide) (at2_0 okA) LA25c
end P512E
