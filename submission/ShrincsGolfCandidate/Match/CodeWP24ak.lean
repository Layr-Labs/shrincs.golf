import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 24, first moment, law of round 1. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def KA24 : List (List (List (List ℕ))) := lw4% 0 1 288 146 24 OP11 ON11
theorem KA24c : lw1 1 288 146 24 OP11 ON11 (fun L => bN (eq4 L KA24)) = 1 := by decide +kernel
end PWE
