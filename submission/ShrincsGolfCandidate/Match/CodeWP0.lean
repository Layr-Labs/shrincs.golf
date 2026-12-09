import ShrincsGolfCandidate.Match.CodeWPathCut
/-! Path tables, weighted middle code: loads 0 to 13. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cA0 : midW mA 0 12 (P512.init 0 mA.T) (fun V => run1 0 288 146 50 0 OP11 ON11 V fun V => run0 0 288 146 50 0 OP01 ON01 V (cmp mA 0 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldA0 : Ld mA 0 0 0 0 0 0 0 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA0
theorem cB0 : midW mB 0 12 (P512.init 0 mB.T) (fun V => run1 1 313 171 50 0 OP12 ON12 V fun V => run0 1 313 171 50 0 OP02 ON02 V (cmp mB 0 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldB0 : Ld mB 0 0 0 0 0 0 0 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB0
theorem cA1 : midW mA 1 12 (P512.init 1 mA.T) (fun V => run1 0 288 146 50 1 OP11 ON11 V fun V => run0 0 288 146 50 1 OP01 ON01 V (cmp mA 1 0 0 0 0 0 0)) = 1 := by decide +kernel
theorem ldA1 : Ld mA 1 0 0 0 0 0 0 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA1
theorem cB1 : midW mB 1 12 (P512.init 1 mB.T) (fun V => run1 1 313 171 50 1 OP12 ON12 V fun V => run0 1 313 171 50 1 OP02 ON02 V (cmp mB 1 0 0 0 2 2 2)) = 1 := by decide +kernel
theorem ldB1 : Ld mB 1 0 0 0 2 2 2 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB1
theorem cA2 : midW mA 2 12 (P512.init 2 mA.T) (fun V => run1 0 288 146 50 2 OP11 ON11 V fun V => run0 0 288 146 50 2 OP01 ON01 V (cmp mA 2 49 48 46 53 34 31)) = 1 := by decide +kernel
theorem ldA2 : Ld mA 2 49 48 46 53 34 31 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA2
theorem cB2 : midW mB 2 12 (P512.init 2 mB.T) (fun V => run1 1 313 171 50 2 OP12 ON12 V fun V => run0 1 313 171 50 2 OP02 ON02 V (cmp mB 2 49 48 46 168 52 20)) = 1 := by decide +kernel
theorem ldB2 : Ld mB 2 49 48 46 168 52 20 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB2
theorem cA3 : midW mA 3 12 (P512.init 3 mA.T) (fun V => run1 0 288 146 50 3 OP11 ON11 V fun V => run0 0 288 146 50 3 OP01 ON01 V (cmp mA 3 49 48 46 255 62 33)) = 1 := by decide +kernel
theorem ldA3 : Ld mA 3 49 48 46 255 62 33 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA3
theorem cB3 : midW mB 3 12 (P512.init 3 mB.T) (fun V => run1 1 313 171 50 3 OP12 ON12 V fun V => run0 1 313 171 50 3 OP02 ON02 V (cmp mB 3 49 48 46 1150 314 101)) = 1 := by decide +kernel
theorem ldB3 : Ld mB 3 49 48 46 1150 314 101 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB3
theorem cA4 : midW mA 4 12 (P512.init 4 mA.T) (fun V => run1 0 288 146 50 4 OP11 ON11 V fun V => run0 0 288 146 50 4 OP01 ON01 V (cmp mA 4 50 48 46 1825 201 46)) = 1 := by decide +kernel
theorem ldA4 : Ld mA 4 50 48 46 1825 201 46 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA4
theorem cB4 : midW mB 4 12 (P512.init 4 mB.T) (fun V => run1 1 313 171 50 4 OP12 ON12 V fun V => run0 1 313 171 50 4 OP02 ON02 V (cmp mB 4 50 48 46 4260 1338 429)) = 1 := by decide +kernel
theorem ldB4 : Ld mB 4 50 48 46 4260 1338 429 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB4
theorem cA5 : midW mA 5 12 (P512.init 5 mA.T) (fun V => run1 0 288 146 50 5 OP11 ON11 V fun V => run0 0 288 146 50 5 OP01 ON01 V (cmp mA 5 50 48 47 7342 821 231)) = 1 := by decide +kernel
theorem ldA5 : Ld mA 5 50 48 47 7342 821 231 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA5
theorem cB5 : midW mB 5 12 (P512.init 5 mB.T) (fun V => run1 1 313 171 50 5 OP12 ON12 V fun V => run0 1 313 171 50 5 OP02 ON02 V (cmp mB 5 50 48 47 14951 4621 1343)) = 1 := by decide +kernel
theorem ldB5 : Ld mB 5 50 48 47 14951 4621 1343 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB5
theorem cA6 : midW mA 6 12 (P512.init 6 mA.T) (fun V => run1 0 288 146 50 6 OP11 ON11 V fun V => run0 0 288 146 50 6 OP01 ON01 V (cmp mA 6 50 48 47 24622 2535 511)) = 1 := by decide +kernel
theorem ldA6 : Ld mA 6 50 48 47 24622 2535 511 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA6
theorem cB6 : midW mB 6 12 (P512.init 6 mB.T) (fun V => run1 1 313 171 50 6 OP12 ON12 V fun V => run0 1 313 171 50 6 OP02 ON02 V (cmp mB 6 50 48 47 45716 13947 4103)) = 1 := by decide +kernel
theorem ldB6 : Ld mB 6 50 48 47 45716 13947 4103 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB6
theorem cA7 : midW mA 7 12 (P512.init 7 mA.T) (fun V => run1 0 288 146 50 7 OP11 ON11 V fun V => run0 0 288 146 50 7 OP01 ON01 V (cmp mA 7 50 48 47 73901 7485 1344)) = 1 := by decide +kernel
theorem ldA7 : Ld mA 7 50 48 47 73901 7485 1344 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA7
theorem cB7 : midW mB 7 12 (P512.init 7 mB.T) (fun V => run1 1 313 171 50 7 OP12 ON12 V fun V => run0 1 313 171 50 7 OP02 ON02 V (cmp mB 7 50 48 47 126727 38212 11383)) = 1 := by decide +kernel
theorem ldB7 : Ld mB 7 50 48 47 126727 38212 11383 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB7
theorem cA8 : midW mA 8 12 (P512.init 8 mA.T) (fun V => run1 0 288 146 50 8 OP11 ON11 V fun V => run0 0 288 146 50 8 OP01 ON01 V (cmp mA 8 50 48 47 203249 20605 3600)) = 1 := by decide +kernel
theorem ldA8 : Ld mA 8 50 48 47 203249 20605 3600 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA8
theorem cB8 : midW mB 8 12 (P512.init 8 mB.T) (fun V => run1 1 313 171 50 8 OP12 ON12 V fun V => run0 1 313 171 50 8 OP02 ON02 V (cmp mB 8 50 48 47 325842 97238 29313)) = 1 := by decide +kernel
theorem ldB8 : Ld mB 8 50 48 47 325842 97238 29313 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB8
theorem cA9 : midW mA 9 12 (P512.init 9 mA.T) (fun V => run1 0 288 146 50 9 OP11 ON11 V fun V => run0 0 288 146 50 9 OP01 ON01 V (cmp mA 9 50 48 47 521164 53115 9306)) = 1 := by decide +kernel
theorem ldA9 : Ld mA 9 50 48 47 521164 53115 9306 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA9
theorem cB9 : midW mB 9 12 (P512.init 9 mB.T) (fun V => run1 1 313 171 50 9 OP12 ON12 V fun V => run0 1 313 171 50 9 OP02 ON02 V (cmp mB 9 50 48 47 788459 233187 71091)) = 1 := by decide +kernel
theorem ldB9 : Ld mB 9 50 48 47 788459 233187 71091 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB9
theorem cA10 : midW mA 10 12 (P512.init 10 mA.T) (fun V => run1 0 288 146 50 10 OP11 ON11 V fun V => run0 0 288 146 50 10 OP01 ON01 V (cmp mA 10 50 48 47 1261382 129340 22933)) = 1 := by decide +kernel
theorem ldA10 : Ld mA 10 50 48 47 1261382 129340 22933 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA10
theorem cB10 : midW mB 10 12 (P512.init 10 mB.T) (fun V => run1 1 313 171 50 10 OP12 ON12 V fun V => run0 1 313 171 50 10 OP02 ON02 V (cmp mB 10 50 48 47 1813374 532272 164014)) = 1 := by decide +kernel
theorem ldB10 : Ld mB 10 50 48 47 1813374 532272 164014 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB10
theorem cA11 : midW mA 11 12 (P512.init 11 mA.T) (fun V => run1 0 288 146 50 11 OP11 ON11 V fun V => run0 0 288 146 50 11 OP01 ON01 V (cmp mA 11 50 48 47 2907694 299943 53951)) = 1 := by decide +kernel
theorem ldA11 : Ld mA 11 50 48 47 2907694 299943 53951 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA11
theorem cB11 : midW mB 11 12 (P512.init 11 mB.T) (fun V => run1 1 313 171 50 11 OP12 ON12 V fun V => run0 1 313 171 50 11 OP02 ON02 V (cmp mB 11 50 48 47 3992500 1164767 362602)) = 1 := by decide +kernel
theorem ldB11 : Ld mB 11 50 48 47 3992500 1164767 362602 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB11
theorem cA12 : midW mA 12 12 (P512.init 12 mA.T) (fun V => run1 0 288 146 50 12 OP11 ON11 V fun V => run0 0 288 146 50 12 OP01 ON01 V (cmp mA 12 50 48 47 6426989 666798 121705)) = 1 := by decide +kernel
theorem ldA12 : Ld mA 12 50 48 47 6426989 666798 121705 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA12
theorem cB12 : midW mB 12 12 (P512.init 12 mB.T) (fun V => run1 1 313 171 50 12 OP12 ON12 V fun V => run0 1 313 171 50 12 OP02 ON02 V (cmp mB 12 50 48 47 8460734 2456742 772415)) = 1 := by decide +kernel
theorem ldB12 : Ld mB 12 50 48 47 8460734 2456742 772415 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB12
theorem cA13 : midW mA 13 12 (P512.init 13 mA.T) (fun V => run1 0 288 146 50 13 OP11 ON11 V fun V => run0 0 288 146 50 13 OP01 ON01 V (cmp mA 13 50 48 47 13692458 1428505 264469)) = 1 := by decide +kernel
theorem ldA13 : Ld mA 13 50 48 47 13692458 1428505 264469 := ld0 okA (by decide) (by decide) ot1.1 ot0.1 cA13
theorem cB13 : midW mB 13 12 (P512.init 13 mB.T) (fun V => run1 1 313 171 50 13 OP12 ON12 V fun V => run0 1 313 171 50 13 OP02 ON02 V (cmp mB 13 50 48 47 17331138 5015512 1592211)) = 1 := by decide +kernel
theorem ldB13 : Ld mB 13 50 48 47 17331138 5015512 1592211 := ld0 okB (by decide) (by decide) ot1.2 ot0.2 cB13
end PWE
