import ShrincsGolfCandidate.Match.CodeWP28b4
/-! Path tables, weighted middle code: load 28, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NB28r : rk1 1 313 50 28 KB28 MB28 (fun R => bN (eq3 R NB28)) = 1 := by decide +kernel
theorem NB28a : At1 mB 28 NB28 := r1_lit (V := MB28) okB (by decide) MB28a ot1.2 (run1_cut KB28c NB28r)
end PWE
