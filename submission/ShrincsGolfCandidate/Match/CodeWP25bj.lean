import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 25, second moment, law of round 0. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def JB25 : List (List (List (List ℕ))) := lw4% 1 2 313 171 25 OP02 ON02
theorem JB25c : lw0 2 313 171 25 OP02 ON02 (fun L => bN (eq4 L JB25)) = 1 := by decide +kernel
end PWE
