import ShrincsGolfCandidate.Match.CodeWP24b2
import ShrincsGolfCandidate.Match.CodeWP24bj
/-! Path tables, weighted middle code: load 24, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NB24r : rk1 1 313 50 24 KB24 MB24 (fun R => bN (eq3 R NB24)) = 1 := by decide +kernel
theorem NB24a : At1 mB 24 NB24 := r1_lit (V := MB24) okB (by decide) MB24a ot1.2 (run1_cut KB24c NB24r)
theorem cB24 : rk0 1 313 50 24 JB24 NB24 (cmp mB 24 50 48 47 9819175825 2911102958 1021810195) = 1 := by decide +kernel
theorem ldB24 : Ld mB 24 50 48 47 9819175825 2911102958 1021810195 := ld1 okB (by decide) (by decide) NB24a ot0.2 (run0_cut JB24c cB24)
end PWE
