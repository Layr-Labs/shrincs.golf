import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 26, second moment, law of round 0. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def JB26 : List (List (List (List ℕ))) := lw4% 1 2 313 171 26 OP02W ON02W
theorem JB26c : lw0W 2 313 171 26 OP02W ON02W (fun L => bN (eq4 L JB26)) = 1 := by decide +kernel
end PWE
