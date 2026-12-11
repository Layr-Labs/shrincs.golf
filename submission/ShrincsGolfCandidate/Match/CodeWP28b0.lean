import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 28, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB28 : List (List (List ℕ)) := ck3W% 28 14100 (midP mB 28 3 (P512.init 28 mB.T) (pk3b 28 14100))
theorem LB28c : midP mB 28 3 (P512.init 28 mB.T) (fun R => bN (eq3 R LB28)) = 1 := by decide +kernel
theorem LB28a : At2 mB 28 3 LB28 := mid_lit (j := 0) (n := 3) (i := 3) (V := (P512.init 28 mB.T)) okB (by decide) (Eq.refl 3) (by decide) (at2_0 okB) LB28c
end PWE
