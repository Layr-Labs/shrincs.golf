import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LB22 : List (List (List ℕ)) := ck3% 22 14100 (midP mB 22 6 (P512.init 22 mB.T) (pk3b 22 14100))
theorem LB22c : midP mB 22 6 (P512.init 22 mB.T) (fun R => bN (eq3 R LB22)) = 1 := by decide +kernel
theorem LB22a : At2 mB 22 6 LB22 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 22 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB22c
end P512E
