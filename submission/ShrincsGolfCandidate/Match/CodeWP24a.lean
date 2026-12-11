import ShrincsGolfCandidate.Match.CodeWP24a2
import ShrincsGolfCandidate.Match.CodeWP24aj
/-! Path tables, weighted middle code: load 24, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NA24r : rk1 0 288 50 24 KA24 MA24 (fun R => bN (eq3 R NA24)) = 1 := by decide +kernel
theorem NA24a : At1 mA 24 NA24 := r1_lit (V := MA24) okA (by decide) MA24a ot1.1 (run1_cut KA24c NA24r)
theorem cA24 : rk0 0 288 50 24 JA24 NA24 (cmp mA 24 50 48 47 11024765864 1227271809 258098149) = 1 := by decide +kernel
theorem ldA24 : Ld mA 24 50 48 47 11024765864 1227271809 258098149 := ld1 okA (by decide) (by decide) NA24a ot0.1 (run0_cut JA24c cA24)
end PWE
