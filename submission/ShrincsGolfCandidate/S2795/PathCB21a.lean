import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LB21 : List (List (List ℕ)) := ck3% 21 14100 (midP mB 21 6 (P512.init 21 mB.T) (pk3b 21 14100))
theorem LB21c : midP mB 21 6 (P512.init 21 mB.T) (fun R => bN (eq3 R LB21)) = 1 := by decide +kernel
theorem LB21a : At2 mB 21 6 LB21 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 21 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB21c
end P512E
