import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 23, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB23 : List (List (List ℕ)) := ck3W% 23 14100 (midP mB 23 6 (P512.init 23 mB.T) (pk3b 23 14100))
theorem LB23c : midP mB 23 6 (P512.init 23 mB.T) (fun R => bN (eq3 R LB23)) = 1 := by decide +kernel
theorem LB23a : At2 mB 23 6 LB23 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 23 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB23c
end PWE
