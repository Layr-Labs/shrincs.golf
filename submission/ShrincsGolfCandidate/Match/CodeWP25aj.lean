import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: load 25, first moment, law of round 0. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def JA25 : List (List (List (List ℕ))) := lw4% 1 1 288 146 25 OP01 ON01
theorem JA25c : lw0 1 288 146 25 OP01 ON01 (fun L => bN (eq4 L JA25)) = 1 := by decide +kernel
end PWE
