import ShrincsGolfCandidate.S2795.PathCA25a
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LA25b : List (List (List ℕ)) := ck3% 25 12600 (midP mA 25 4 LA25 (pk3b 25 12600))
theorem LA25bc : midP mA 25 4 LA25 (fun R => bN (eq3 R LA25b)) = 1 := by decide +kernel
theorem LA25ba : At2 mA 25 9 LA25b := mid_lit (j := 5) (n := 4) (i := 9) (V := LA25) okA (by decide) (Eq.refl 9) (by decide) LA25a LA25bc
end P512E
