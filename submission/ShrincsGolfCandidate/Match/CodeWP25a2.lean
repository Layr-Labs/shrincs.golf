import ShrincsGolfCandidate.Match.CodeWP25a1
import ShrincsGolfCandidate.Match.CodeWP25ak
/-! Path tables, weighted middle code: load 25, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
noncomputable def NA25 : List (List (List ℕ)) := ck3W% 25 14500 (rk1 0 288 50 25 KA25 MA25 (pk3b 25 14500))
end PWE
