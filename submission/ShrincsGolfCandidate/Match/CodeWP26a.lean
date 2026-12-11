import ShrincsGolfCandidate.Match.CodeWP26a4
import ShrincsGolfCandidate.Match.CodeWP26aj
/-! Path tables, weighted middle code: load 26, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cA26 : rk0 0 288 50 26 JA26 NA26 (cmp mA 26 50 48 47 24178867746 2678674873 574152080) = 1 := by decide +kernel
theorem ldA26 : Ld mA 26 50 48 47 24178867746 2678674873 574152080 := ld1 okA (by decide) (by decide) NA26a ot0.1 (run0_cut JA26c cA26)
end PWE
