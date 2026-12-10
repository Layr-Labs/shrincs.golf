import ShrincsGolfCandidate.Match.CodeWP28b5
import ShrincsGolfCandidate.Match.CodeWP28bj
/-! Path tables, weighted middle code: load 28, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cB28 : rk0 1 313 50 28 JB28 NB28 (cmp mB 28 50 49 47 56579376765 13126596593 6140605756) = 1 := by decide +kernel
theorem ldB28 : Ld mB 28 50 49 47 56579376765 13126596593 6140605756 := ld1 okB (by decide) (by decide) NB28a ot0W.2 (run0_cut JB28c cB28)
end PWE
