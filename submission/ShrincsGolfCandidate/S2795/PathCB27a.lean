import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LB27 : List (List (List ℕ)) := ck3% 27 14100 (midP mB 27 5 (P512.init 27 mB.T) (pk3b 27 14100))
theorem LB27c : midP mB 27 5 (P512.init 27 mB.T) (fun R => bN (eq3 R LB27)) = 1 := by decide +kernel
theorem LB27a : At2 mB 27 5 LB27 := mid_lit (j := 0) (n := 5) (i := 5) (V := (P512.init 27 mB.T)) okB (by decide) (Eq.refl 5) (by decide) (at2_0 okB) LB27c
end P512E
