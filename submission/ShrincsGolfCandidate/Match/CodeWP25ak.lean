import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 25, first moment, law of round 1. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def KA25 : List (List (List (List ℕ))) := lw4% 0 1 288 146 25 OP11 ON11
theorem KA25c : lw1 1 288 146 25 OP11 ON11 (fun L => bN (eq4 L KA25)) = 1 := by decide +kernel
end PWE
