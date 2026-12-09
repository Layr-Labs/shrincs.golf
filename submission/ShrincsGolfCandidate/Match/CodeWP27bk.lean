import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 27, second moment, law of round 1. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def KB27 : List (List (List (List ℕ))) := lw4% 0 2 313 171 27 OP12 ON12
theorem KB27c : lw1 2 313 171 27 OP12 ON12 (fun L => bN (eq4 L KB27)) = 1 := by decide +kernel
end PWE
