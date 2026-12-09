import ShrincsGolfCandidate.Match.CodeWP27b4
import ShrincsGolfCandidate.Match.CodeWP27bj
/-! Path tables, weighted middle code: load 27, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cB27 : rk0 1 313 50 27 JB27 NB27 (cmp mB 27 50 48 47 39276550528 11853508682 4272746109) = 1 := by decide +kernel
theorem ldB27 : Ld mB 27 50 48 47 39276550528 11853508682 4272746109 := ld1 okB (by decide) (by decide) NB27a ot0.2 (run0_cut JB27c cB27)
end PWE
