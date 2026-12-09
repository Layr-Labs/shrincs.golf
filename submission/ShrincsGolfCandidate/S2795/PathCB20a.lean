import ShrincsGolfCandidate.S2795.PathFin
import ShrincsGolfCandidate.S2795.PathOC
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
/-! Generated certificate of the path tables (`PathFin.lean`). -/
namespace P512E
noncomputable def LB20 : List (List (List ℕ)) := ck3% 20 14100 (midP mB 20 6 (P512.init 20 mB.T) (pk3b 20 14100))
theorem LB20c : midP mB 20 6 (P512.init 20 mB.T) (fun R => bN (eq3 R LB20)) = 1 := by decide +kernel
theorem LB20a : At2 mB 20 6 LB20 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 20 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB20c
end P512E
