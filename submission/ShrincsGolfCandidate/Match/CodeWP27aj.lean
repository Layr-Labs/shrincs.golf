import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 27, first moment, law of round 0. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def JA27 : List (List (List (List ℕ))) := lw4% 1 1 288 146 27 OP01W ON01W
theorem JA27c : lw0W 1 288 146 27 OP01W ON01W (fun L => bN (eq4 L JA27)) = 1 := by decide +kernel
end PWE
