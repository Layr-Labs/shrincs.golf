import ShrincsGolfCandidate.Match.CodeWP25a2
import ShrincsGolfCandidate.Match.CodeWP25aj
/-! Path tables, weighted middle code: load 25, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NA25r : rk1 0 288 50 25 KA25 MA25 (fun R => bN (eq3 R NA25)) = 1 := by decide +kernel
theorem NA25a : At1 mA 25 NA25 := r1_lit (V := MA25) okA (by decide) MA25a ot1.1 (run1_cut KA25c NA25r)
theorem cA25 : rk0 0 288 50 25 JA25 NA25 (cmp mA 25 50 48 47 14797754621 1628609574 345656327) = 1 := by decide +kernel
theorem ldA25 : Ld mA 25 50 48 47 14797754621 1628609574 345656327 := ld1 okA (by decide) (by decide) NA25a ot0.1 (run0_cut JA25c cA25)
end PWE
