import ShrincsGolfCandidate.Match.CodeWP27b3
/-! Path tables, weighted middle code: load 27, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NB27r : rk1 1 313 50 27 KB27 MB27 (fun R => bN (eq3 R NB27)) = 1 := by decide +kernel
theorem NB27a : At1 mB 27 NB27 := r1_lit (V := MB27) okB (by decide) MB27a ot1.2 (run1_cut KB27c NB27r)
end PWE
