import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 24, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def LB24 : List (List (List ℕ)) := ck3W% 24 14100 (midP mB 24 6 (P512.init 24 mB.T) (pk3b 24 14100))
theorem LB24c : midP mB 24 6 (P512.init 24 mB.T) (fun R => bN (eq3 R LB24)) = 1 := by decide +kernel
theorem LB24a : At2 mB 24 6 LB24 := mid_lit (j := 0) (n := 6) (i := 6) (V := (P512.init 24 mB.T)) okB (by decide) (Eq.refl 6) (by decide) (at2_0 okB) LB24c
end PWE
