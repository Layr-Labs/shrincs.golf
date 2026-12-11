import ShrincsGolfCandidate.Match.CodeWP28a5
import ShrincsGolfCandidate.Match.CodeWP28aj
/-! Path tables, weighted middle code: load 28, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cA28 : rk0 0 288 50 28 JA28 NA28 (cmp mA 28 50 48 47 76483645576 8743259578 1912034683) = 1 := by decide +kernel
theorem ldA28 : Ld mA 28 50 48 47 76483645576 8743259578 1912034683 := ld1 okA (by decide) (by decide) NA28a ot0.1 (run0_cut JA28c cA28)
end PWE
