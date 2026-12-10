import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: loads 14 to 16. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cA14 : midW mA 14 12 (P512.init 14 mA.T) (fun V => run1W 0 288 146 50 14 OP11W ON11W V fun V => run0W 0 288 146 50 14 OP01W ON01W V (cmp mA 14 50 49 47 24398844 3206969 460102)) = 1 := by decide +kernel
theorem ldA14 : Ld mA 14 50 49 47 24398844 3206969 460102 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA14
theorem cB14 : midW mB 14 12 (P512.init 14 mB.T) (fun V => run1W 1 313 171 50 14 OP12W ON12W V fun V => run0W 1 313 171 50 14 OP02W ON02W V (cmp mB 14 50 49 47 31163254 7150389 2828665)) = 1 := by decide +kernel
theorem ldB14 : Ld mB 14 50 49 47 31163254 7150389 2828665 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB14
theorem cA15 : midW mA 15 12 (P512.init 15 mA.T) (fun V => run1W 0 288 146 50 15 OP11W ON11W V fun V => run0W 0 288 146 50 15 OP01W ON01W V (cmp mA 15 50 49 47 49055297 6442880 943670)) = 1 := by decide +kernel
theorem ldA15 : Ld mA 15 50 49 47 49055297 6442880 943670 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA15
theorem cB15 : midW mB 15 12 (P512.init 15 mB.T) (fun V => run1W 1 313 171 50 15 OP12W ON12W V fun V => run0W 1 313 171 50 15 OP02W ON02W V (cmp mB 15 50 49 47 60369655 13795278 5527958)) = 1 := by decide +kernel
theorem ldB15 : Ld mB 15 50 49 47 60369655 13795278 5527958 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB15
theorem cA16 : midW mA 16 12 (P512.init 16 mA.T) (fun V => run1W 0 288 146 50 16 OP11W ON11W V fun V => run0W 0 288 146 50 16 OP01W ON01W V (cmp mA 16 50 49 47 96011174 12607674 1882791)) = 1 := by decide +kernel
theorem ldA16 : Ld mA 16 50 49 47 96011174 12607674 1882791 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA16
theorem cB16 : midW mB 16 12 (P512.init 16 mB.T) (fun V => run1W 1 313 171 50 16 OP12W ON12W V fun V => run0W 1 313 171 50 16 OP02W ON02W V (cmp mB 16 50 49 47 114020701 25978387 10541818)) = 1 := by decide +kernel
theorem ldB16 : Ld mB 16 50 49 47 114020701 25978387 10541818 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB16
end PWE
