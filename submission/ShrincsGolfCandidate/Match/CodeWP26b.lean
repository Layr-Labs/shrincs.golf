import ShrincsGolfCandidate.Match.CodeWP26b4
import ShrincsGolfCandidate.Match.CodeWP26bj
/-! Path tables, weighted middle code: load 26, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cB26 : rk0 1 313 50 26 JB26 NB26 (cmp mB 26 50 48 47 25047001017 7512246402 2684085358) = 1 := by decide +kernel
theorem ldB26 : Ld mB 26 50 48 47 25047001017 7512246402 2684085358 := ld1 okB (by decide) (by decide) NB26a ot0.2 (run0_cut JB26c cB26)
end PWE
