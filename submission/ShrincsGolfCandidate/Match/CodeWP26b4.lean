import ShrincsGolfCandidate.Match.CodeWP26b3
/-! Path tables, weighted middle code: load 26, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NB26r : rk1 1 313 50 26 KB26 MB26 (fun R => bN (eq3 R NB26)) = 1 := by decide +kernel
theorem NB26a : At1 mB 26 NB26 := r1_lit (V := MB26) okB (by decide) MB26a ot1.2 (run1_cut KB26c NB26r)
end PWE
