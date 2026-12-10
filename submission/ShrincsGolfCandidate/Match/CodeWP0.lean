import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: loads 0 to 13. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cA0 : midW mA 0 12 (P512.init 0 mA.T) (fun V => run1W 0 288 146 50 0 OP11W ON11W V fun V => run0W 0 288 146 50 0 OP01W ON01W V (cmp mA 0 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldA0 : Ld mA 0 0 0 0 0 0 0 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA0
theorem cB0 : midW mB 0 12 (P512.init 0 mB.T) (fun V => run1W 1 313 171 50 0 OP12W ON12W V fun V => run0W 1 313 171 50 0 OP02W ON02W V (cmp mB 0 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldB0 : Ld mB 0 0 0 0 0 0 0 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB0
theorem cA1 : midW mA 1 12 (P512.init 1 mA.T) (fun V => run1W 0 288 146 50 1 OP11W ON11W V fun V => run0W 0 288 146 50 1 OP01W ON01W V (cmp mA 1 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldA1 : Ld mA 1 0 0 0 0 0 0 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA1
theorem cB1 : midW mB 1 12 (P512.init 1 mB.T) (fun V => run1W 1 313 171 50 1 OP12W ON12W V fun V => run0W 1 313 171 50 1 OP02W ON02W V (cmp mB 1 0 0 0 1 1 1)) = 1 := by decide +kernel
theorem ldB1 : Ld mB 1 0 0 0 1 1 1 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB1
theorem cA2 : midW mA 2 12 (P512.init 2 mA.T) (fun V => run1W 0 288 146 50 2 OP11W ON11W V fun V => run0W 0 288 146 50 2 OP01W ON01W V (cmp mA 2 50 49 0 27 4 0)) = 1 := by decide +kernel
theorem ldA2 : Ld mA 2 50 49 0 27 4 0 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA2
theorem cB2 : midW mB 2 12 (P512.init 2 mB.T) (fun V => run1W 1 313 171 50 2 OP12W ON12W V fun V => run0W 1 313 171 50 2 OP02W ON02W V (cmp mB 2 50 49 0 119 34 12)) = 1 := by decide +kernel
theorem ldB2 : Ld mB 2 50 49 0 119 34 12 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB2
theorem cA3 : midW mA 3 12 (P512.init 3 mA.T) (fun V => run1W 0 288 146 50 3 OP11W ON11W V fun V => run0W 0 288 146 50 3 OP01W ON01W V (cmp mA 3 50 48 47 261 24 5)) = 1 := by decide +kernel
theorem ldA3 : Ld mA 3 50 48 47 261 24 5 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA3
theorem cB3 : midW mB 3 12 (P512.init 3 mB.T) (fun V => run1W 1 313 171 50 3 OP12W ON12W V fun V => run0W 1 313 171 50 3 OP02W ON02W V (cmp mB 3 50 48 47 834 258 72)) = 1 := by decide +kernel
theorem ldB3 : Ld mB 3 50 48 47 834 258 72 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB3
theorem cA4 : midW mA 4 12 (P512.init 4 mA.T) (fun V => run1W 0 288 146 50 4 OP11W ON11W V fun V => run0W 0 288 146 50 4 OP01W ON01W V (cmp mA 4 50 49 47 1414 199 22)) = 1 := by decide +kernel
theorem ldA4 : Ld mA 4 50 49 47 1414 199 22 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA4
theorem cB4 : midW mB 4 12 (P512.init 4 mB.T) (fun V => run1W 1 313 171 50 4 OP12W ON12W V fun V => run0W 1 313 171 50 4 OP02W ON02W V (cmp mB 4 50 49 47 3696 977 320)) = 1 := by decide +kernel
theorem ldB4 : Ld mB 4 50 49 47 3696 977 320 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB4
theorem cA5 : midW mA 5 12 (P512.init 5 mA.T) (fun V => run1W 0 288 146 50 5 OP11W ON11W V fun V => run0W 0 288 146 50 5 OP01W ON01W V (cmp mA 5 50 49 47 5800 800 87)) = 1 := by decide +kernel
theorem ldA5 : Ld mA 5 50 49 47 5800 800 87 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA5
theorem cB5 : midW mB 5 12 (P512.init 5 mB.T) (fun V => run1W 1 313 171 50 5 OP12W ON12W V fun V => run0W 1 313 171 50 5 OP02W ON02W V (cmp mB 5 50 49 47 13088 3368 1137)) = 1 := by decide +kernel
theorem ldB5 : Ld mB 5 50 49 47 13088 3368 1137 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB5
theorem cA6 : midW mA 6 12 (P512.init 6 mA.T) (fun V => run1W 0 288 146 50 6 OP11W ON11W V fun V => run0W 0 288 146 50 6 OP01W ON01W V (cmp mA 6 50 49 47 19977 2719 304)) = 1 := by decide +kernel
theorem ldA6 : Ld mA 6 50 49 47 19977 2719 304 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA6
theorem cB6 : midW mB 6 12 (P512.init 6 mB.T) (fun V => run1W 1 313 171 50 6 OP12W ON12W V fun V => run0W 1 313 171 50 6 OP02W ON02W V (cmp mB 6 50 49 47 40274 10135 3510)) = 1 := by decide +kernel
theorem ldB6 : Ld mB 6 50 49 47 40274 10135 3510 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB6
theorem cA7 : midW mA 7 12 (P512.init 7 mA.T) (fun V => run1W 0 288 146 50 7 OP11W ON11W V fun V => run0W 0 288 146 50 7 OP01W ON01W V (cmp mA 7 50 49 47 60885 8215 955)) = 1 := by decide +kernel
theorem ldA7 : Ld mA 7 50 49 47 60885 8215 955 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA7
theorem cB7 : midW mB 7 12 (P512.init 7 mB.T) (fun V => run1W 1 313 171 50 7 OP12W ON12W V fun V => run0W 1 313 171 50 7 OP02W ON02W V (cmp mB 7 50 49 47 112204 27701 9813)) = 1 := by decide +kernel
theorem ldB7 : Ld mB 7 50 49 47 112204 27701 9813 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB7
theorem cA8 : midW mA 8 12 (P512.init 8 mA.T) (fun V => run1W 0 288 146 50 8 OP11W ON11W V fun V => run0W 0 288 146 50 8 OP01W ON01W V (cmp mA 8 50 49 47 169286 22689 2746)) = 1 := by decide +kernel
theorem ldA8 : Ld mA 8 50 49 47 169286 22689 2746 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA8
theorem cB8 : midW mB 8 12 (P512.init 8 mB.T) (fun V => run1W 1 313 171 50 8 OP12W ON12W V fun V => run0W 1 313 171 50 8 OP02W ON02W V (cmp mB 8 50 49 47 289713 70355 25424)) = 1 := by decide +kernel
theorem ldB8 : Ld mB 8 50 49 47 289713 70355 25424 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB8
theorem cA9 : midW mA 9 12 (P512.init 9 mA.T) (fun V => run1W 0 288 146 50 9 OP11W ON11W V fun V => run0W 0 288 146 50 9 OP01W ON01W V (cmp mA 9 50 49 47 437830 58365 7323)) = 1 := by decide +kernel
theorem ldA9 : Ld mA 9 50 49 47 437830 58365 7323 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA9
theorem cB9 : midW mB 9 12 (P512.init 9 mB.T) (fun V => run1W 1 313 171 50 9 OP12W ON12W V fun V => run0W 1 313 171 50 9 OP02W ON02W V (cmp mB 9 50 49 47 703595 168463 61975)) = 1 := by decide +kernel
theorem ldB9 : Ld mB 9 50 49 47 703595 168463 61975 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB9
theorem cA10 : midW mA 10 12 (P512.init 10 mA.T) (fun V => run1W 0 288 146 50 10 OP11W ON11W V fun V => run0W 0 288 146 50 10 OP01W ON01W V (cmp mA 10 50 49 47 1067332 141660 18358)) = 1 := by decide +kernel
theorem ldA10 : Ld mA 10 50 49 47 1067332 141660 18358 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA10
theorem cB10 : midW mB 10 12 (P512.init 10 mB.T) (fun V => run1W 1 313 171 50 10 OP12W ON12W V fun V => run0W 1 313 171 50 10 OP02W ON02W V (cmp mB 10 50 49 47 1623478 384067 143615)) = 1 := by decide +kernel
theorem ldB10 : Ld mB 10 50 49 47 1623478 384067 143615 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB10
theorem cA11 : midW mA 11 12 (P512.init 11 mA.T) (fun V => run1W 0 288 146 50 11 OP11W ON11W V fun V => run0W 0 288 146 50 11 OP01W ON01W V (cmp mA 11 50 49 47 2475694 327425 43685)) = 1 := by decide +kernel
theorem ldA11 : Ld mA 11 50 49 47 2475694 327425 43685 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA11
theorem cB11 : midW mB 11 12 (P512.init 11 mB.T) (fun V => run1W 1 313 171 50 11 OP12W ON12W V fun V => run0W 1 313 171 50 11 OP02W ON02W V (cmp mB 11 50 49 47 3585064 839604 318748)) = 1 := by decide +kernel
theorem ldB11 : Ld mB 11 50 49 47 3585064 839604 318748 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB11
theorem cA12 : midW mA 12 12 (P512.init 12 mA.T) (fun V => run1W 0 288 146 50 12 OP11W ON11W V fun V => run0W 0 288 146 50 12 OP01W ON01W V (cmp mA 12 50 49 47 5502199 725693 99405)) = 1 := by decide +kernel
theorem ldA12 : Ld mA 12 50 49 47 5502199 725693 99405 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA12
theorem cB12 : midW mB 12 12 (P512.init 12 mB.T) (fun V => run1W 1 313 171 50 12 OP12W ON12W V fun V => run0W 1 313 171 50 12 OP02W ON02W V (cmp mB 12 50 49 47 7618333 1769348 681390)) = 1 := by decide +kernel
theorem ldB12 : Ld mB 12 50 49 47 7618333 1769348 681390 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB12
theorem cA13 : midW mA 13 12 (P512.init 13 mA.T) (fun V => run1W 0 288 146 50 13 OP11W ON11W V fun V => run0W 0 288 146 50 13 OP01W ON01W V (cmp mA 13 50 49 47 11780064 1550509 217564)) = 1 := by decide +kernel
theorem ldA13 : Ld mA 13 50 49 47 11780064 1550509 217564 := ld0 okA (by decide) (by decide) ot1W.1 ot0W.1 cA13
theorem cB13 : midW mB 13 12 (P512.init 13 mB.T) (fun V => run1W 1 313 171 50 13 OP12W ON12W V fun V => run0W 1 313 171 50 13 OP02W ON02W V (cmp mB 13 50 49 47 15646081 3609261 1409084)) = 1 := by decide +kernel
theorem ldB13 : Ld mB 13 50 49 47 15646081 3609261 1409084 := ld0 okB (by decide) (by decide) ot1W.2 ot0W.2 cB13
end PWE
