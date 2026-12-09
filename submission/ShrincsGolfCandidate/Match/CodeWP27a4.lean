import ShrincsGolfCandidate.Match.CodeWP27a3
/-! Path tables, weighted middle code: load 27, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NA27r : rk1 0 288 50 27 KA27 MA27 (fun R => bN (eq3 R NA27)) = 1 := by decide +kernel
theorem NA27a : At1 mA 27 NA27 := r1_lit (V := MA27) okA (by decide) MA27a ot1.1 (run1_cut KA27c NA27r)
end PWE
