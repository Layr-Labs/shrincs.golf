import ShrincsGolfCandidate.Match.CodeWP26a3
/-! Path tables, weighted middle code: load 26, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NA26r : rk1 0 288 50 26 KA26 MA26 (fun R => bN (eq3 R NA26)) = 1 := by decide +kernel
theorem NA26a : At1 mA 26 NA26 := r1_lit (V := MA26) okA (by decide) MA26a ot1.1 (run1_cut KA26c NA26r)
end PWE
