import ShrincsGolfCandidate.Match.CodeWP27a4
import ShrincsGolfCandidate.Match.CodeWP27aj
/-! Path tables, weighted middle code: load 27, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cA27 : rk0 0 288 50 27 JA27 NA27 (cmp mA 27 50 48 47 47989124989 5449242696 1180342682) = 1 := by decide +kernel
theorem ldA27 : Ld mA 27 50 48 47 47989124989 5449242696 1180342682 := ld1 okA (by decide) (by decide) NA27a ot0.1 (run0_cut JA27c cA27)
end PWE
