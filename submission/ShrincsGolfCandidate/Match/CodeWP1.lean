import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: loads 14 to 16. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cA14 : midW mA 14 12 (P512.init 14 mA.T) (fun V => run1 0 288 146 50 14 OP11 ON11 V fun V => run0 0 288 146 50 14 OP01 ON01 V (cmp mA 14 50 48 47 28233096 2961629 555844)) = 1 := by decide +kernel
theorem ldA14 : Ld mA 14 50 48 47 28233096 2961629 555844 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA14
theorem cB14 : midW mB 14 12 (P512.init 14 mB.T) (fun V => run1 1 313 171 50 14 OP12 ON12 V fun V => run0 1 313 171 50 14 OP02 ON02 V (cmp mB 14 50 48 47 34434799 9944046 3186876)) = 1 := by decide +kernel
theorem ldB14 : Ld mB 14 50 48 47 34434799 9944046 3186876 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB14
theorem cA15 : midW mA 15 12 (P512.init 15 mA.T) (fun V => run1 0 288 146 50 15 OP11 ON11 V fun V => run0 0 288 146 50 15 OP01 ON01 V (cmp mA 15 50 48 47 56531107 5962476 1133782)) = 1 := by decide +kernel
theorem ldA15 : Ld mA 15 50 48 47 56531107 5962476 1133782 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA15
theorem cB15 : midW mB 15 12 (P512.init 15 mB.T) (fun V => run1 1 313 171 50 15 OP12 ON12 V fun V => run0 1 313 171 50 15 OP02 ON02 V (cmp mB 15 50 48 47 66551375 19199832 6210981)) = 1 := by decide +kernel
theorem ldB15 : Ld mB 15 50 48 47 66551375 19199832 6210981 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB15
theorem cA16 : midW mA 16 12 (P512.init 16 mA.T) (fun V => run1 0 288 146 50 16 OP11 ON11 V fun V => run0 0 288 146 50 16 OP01 ON01 V (cmp mA 16 50 48 47 110221335 11689474 2250885)) = 1 := by decide +kernel
theorem ldA16 : Ld mA 16 50 48 47 110221335 11689474 2250885 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA16
theorem cB16 : midW mB 16 12 (P512.init 16 mB.T) (fun V => run1 1 313 171 50 16 OP12 ON12 V fun V => run0 1 313 171 50 16 OP02 ON02 V (cmp mB 16 50 48 47 125414883 36184071 11814082)) = 1 := by decide +kernel
theorem ldB16 : Ld mB 16 50 48 47 125414883 36184071 11814082 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB16
end PWE
