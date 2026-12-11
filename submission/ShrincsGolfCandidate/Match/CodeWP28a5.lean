import ShrincsGolfCandidate.Match.CodeWP28a4
/-! Path tables, weighted middle code: load 28, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NA28r : rk1 0 288 50 28 KA28 MA28 (fun R => bN (eq3 R NA28)) = 1 := by decide +kernel
theorem NA28a : At1 mA 28 NA28 := r1_lit (V := MA28) okA (by decide) MA28a ot1.1 (run1_cut KA28c NA28r)
end PWE
