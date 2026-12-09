import ShrincsGolfCandidate.S2795.PathCA28c
/-! Path tables: load 28, first moment. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace P512E
theorem NA28c : run1 0 288 146 50 28 OP11 ON11 MA28 (fun R => bN (eq3 R NA28)) = 1 := by decide +kernel
theorem NA28a : At1 mA 28 NA28 := r1_lit (V := MA28) okA (by decide) MA28a ot1.1 NA28c
theorem cA28 : run0 0 288 146 50 28 OP01 ON01 NA28 (cmp mA 28 48 47 45 74999747504 10341466495 1859742251) = 1 := by decide +kernel
theorem ldA28 : Ld mA 28 48 47 45 74999747504 10341466495 1859742251 := ld1 okA (by decide) (by decide) NA28a ot0.1 cA28
end P512E
