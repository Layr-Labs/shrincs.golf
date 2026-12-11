import ShrincsGolfCandidate.Match.CodeWP25b2
import ShrincsGolfCandidate.Match.CodeWP25bj
/-! Path tables, weighted middle code: load 25, second moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem NB25r : rk1 1 313 50 25 KB25 MB25 (fun R => bN (eq3 R NB25)) = 1 := by decide +kernel
theorem NB25a : At1 mB 25 NB25 := r1_lit (V := MB25) okB (by decide) MB25a ot1.2 (run1_cut KB25c NB25r)
theorem cB25 : rk0 1 313 50 25 JB25 NB25 (cmp mB 25 50 48 47 15782236673 4705432879 1666389901) = 1 := by decide +kernel
theorem ldB25 : Ld mB 25 50 48 47 15782236673 4705432879 1666389901 := ld1 okB (by decide) (by decide) NB25a ot0.2 (run0_cut JB25c cB25)
end PWE
