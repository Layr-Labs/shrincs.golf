import ShrincsGolfCandidate.Match.CodeWPathCut
import ShrincsGolfCandidate.Match.CodeWPathFracTab
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

-- === CodeWPFrac0 ===
/-! Fractional path tables, weighted middle code: loads 2 to 13. -/
namespace PWE
open P512E
theorem cfA2 : midW mA 2 12 (P512.init 2 mA.T) (fun V => run1 0 288 146 50 2 OP11 ON11 V fun V => run0 0 288 146 50 2 OP01 ON01 V (cmpFrac mA 2 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 21 4 1)) = 1 := by decide +kernel
theorem ldfA2 : LdFrac mA 2 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 21 4 1 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA2
theorem cfB2 : midW mB 2 12 (P512.init 2 mB.T) (fun V => run1 1 313 171 50 2 OP12 ON12 V fun V => run0 1 313 171 50 2 OP02 ON02 V (cmpFrac mB 2 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 103 29 9)) = 1 := by decide +kernel
theorem ldfB2 : LdFrac mB 2 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 103 29 9 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB2
theorem cfA3 : midW mA 3 12 (P512.init 3 mA.T) (fun V => run1 0 288 146 50 3 OP11 ON11 V fun V => run0 0 288 146 50 3 OP01 ON01 V (cmpFrac mA 3 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 200 31 6)) = 1 := by decide +kernel
theorem ldfA3 : LdFrac mA 3 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 200 31 6 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA3
theorem cfB3 : midW mB 3 12 (P512.init 3 mB.T) (fun V => run1 1 313 171 50 3 OP12 ON12 V fun V => run0 1 313 171 50 3 OP02 ON02 V (cmpFrac mB 3 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 721 191 57)) = 1 := by decide +kernel
theorem ldfB3 : LdFrac mB 3 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 721 191 57 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB3
theorem cfA4 : midW mA 4 12 (P512.init 4 mA.T) (fun V => run1 0 288 146 50 4 OP11 ON11 V fun V => run0 0 288 146 50 4 OP01 ON01 V (cmpFrac mA 4 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1081 155 23)) = 1 := by decide +kernel
theorem ldfA4 : LdFrac mA 4 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1081 155 23 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA4
theorem cfB4 : midW mB 4 12 (P512.init 4 mB.T) (fun V => run1 1 313 171 50 4 OP12 ON12 V fun V => run0 1 313 171 50 4 OP02 ON02 V (cmpFrac mB 4 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3193 817 249)) = 1 := by decide +kernel
theorem ldfB4 : LdFrac mB 4 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3193 817 249 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB4
theorem cfA5 : midW mA 5 12 (P512.init 5 mA.T) (fun V => run1 0 288 146 50 5 OP11 ON11 V fun V => run0 0 288 146 50 5 OP01 ON01 V (cmpFrac mA 5 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4437 611 88)) = 1 := by decide +kernel
theorem ldfA5 : LdFrac mA 5 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4437 611 88 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA5
theorem cfB5 : midW mB 5 12 (P512.init 5 mB.T) (fun V => run1 1 313 171 50 5 OP12 ON12 V fun V => run0 1 313 171 50 5 OP02 ON02 V (cmpFrac mB 5 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 11292 2819 874)) = 1 := by decide +kernel
theorem ldfB5 : LdFrac mB 5 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 11292 2819 874 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB5
theorem cfA6 : midW mA 6 12 (P512.init 6 mA.T) (fun V => run1 0 288 146 50 6 OP11 ON11 V fun V => run0 0 288 146 50 6 OP01 ON01 V (cmpFrac mA 6 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 15309 2058 298)) = 1 := by decide +kernel
theorem ldfA6 : LdFrac mA 6 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 15309 2058 298 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA6
theorem cfB6 : midW mB 6 12 (P512.init 6 mB.T) (fun V => run1 1 313 171 50 6 OP12 ON12 V fun V => run0 1 313 171 50 6 OP02 ON02 V (cmpFrac mB 6 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 34688 8486 2677)) = 1 := by decide +kernel
theorem ldfB6 : LdFrac mB 6 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 34688 8486 2677 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB6
theorem cfA7 : midW mA 7 12 (P512.init 7 mA.T) (fun V => run1 0 288 146 50 7 OP11 ON11 V fun V => run0 0 288 146 50 7 OP01 ON01 V (cmpFrac mA 7 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 46735 6184 913)) = 1 := by decide +kernel
theorem ldfA7 : LdFrac mA 7 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 46735 6184 913 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA7
theorem cfB7 : midW mB 7 12 (P512.init 7 mB.T) (fun V => run1 1 313 171 50 7 OP12 ON12 V fun V => run0 1 313 171 50 7 OP02 ON02 V (cmpFrac mB 7 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 96453 23195 7435)) = 1 := by decide +kernel
theorem ldfB7 : LdFrac mB 7 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 96453 23195 7435 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB7
theorem cfA8 : midW mA 8 12 (P512.init 8 mA.T) (fun V => run1 0 288 146 50 8 OP11 ON11 V fun V => run0 0 288 146 50 8 OP01 ON01 V (cmpFrac mA 8 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 130123 17014 2571)) = 1 := by decide +kernel
theorem ldfA8 : LdFrac mA 8 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 130123 17014 2571 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA8
theorem cfB8 : midW mB 8 12 (P512.init 8 mB.T) (fun V => run1 1 313 171 50 8 OP12 ON12 V fun V => run0 1 313 171 50 8 OP02 ON02 V (cmpFrac mB 8 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 248531 58912 19155)) = 1 := by decide +kernel
theorem ldfB8 : LdFrac mB 8 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 248531 58912 19155 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB8
theorem cfA9 : midW mA 9 12 (P512.init 9 mA.T) (fun V => run1 0 288 146 50 9 OP11 ON11 V fun V => run0 0 288 146 50 9 OP01 ON01 V (cmpFrac mA 9 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 336900 43649 6748)) = 1 := by decide +kernel
theorem ldfA9 : LdFrac mA 9 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 336900 43649 6748 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA9
theorem cfB9 : midW mB 9 12 (P512.init 9 mB.T) (fun V => run1 1 313 171 50 9 OP12 ON12 V fun V => run0 1 313 171 50 9 OP02 ON02 V (cmpFrac mB 9 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 602338 141050 46474)) = 1 := by decide +kernel
theorem ldfB9 : LdFrac mB 9 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 602338 141050 46474 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB9
theorem cfA10 : midW mA 10 12 (P512.init 10 mA.T) (fun V => run1 0 288 146 50 10 OP11 ON11 V fun V => run0 0 288 146 50 10 OP01 ON01 V (cmpFrac mA 10 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 821952 105730 16698)) = 1 := by decide +kernel
theorem ldfA10 : LdFrac mA 10 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 821952 105730 16698 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA10
theorem cfB10 : midW mB 10 12 (P512.init 10 mB.T) (fun V => run1 1 313 171 50 10 OP12 ON12 V fun V => run0 1 313 171 50 10 OP02 ON02 V (cmpFrac mB 10 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1387105 321524 107262)) = 1 := by decide +kernel
theorem ldfB10 : LdFrac mB 10 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1387105 321524 107262 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB10
theorem cfA11 : midW mA 11 12 (P512.init 11 mA.T) (fun V => run1 0 288 146 50 11 OP11 ON11 V fun V => run0 0 288 146 50 11 OP01 ON01 V (cmpFrac mA 11 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1907682 244007 39306)) = 1 := by decide +kernel
theorem ldfA11 : LdFrac mA 11 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1907682 244007 39306 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA11
theorem cfB11 : midW mB 11 12 (P512.init 11 mB.T) (fun V => run1 1 313 171 50 11 OP12 ON12 V fun V => run0 1 313 171 50 11 OP02 ON02 V (cmpFrac mB 11 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3057518 702773 237227)) = 1 := by decide +kernel
theorem ldfB11 : LdFrac mB 11 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3057518 702773 237227 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB11
theorem cfA12 : midW mA 12 12 (P512.init 12 mA.T) (fun V => run1 0 288 146 50 12 OP11 ON11 V fun V => run0 0 288 146 50 12 OP01 ON01 V (cmpFrac mA 12 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4241719 540164 88623)) = 1 := by decide +kernel
theorem ldfA12 : LdFrac mA 12 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4241719 540164 88623 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA12
theorem cfB12 : midW mB 12 12 (P512.init 12 mB.T) (fun V => run1 1 313 171 50 12 OP12 ON12 V fun V => run0 1 313 171 50 12 OP02 ON02 V (cmpFrac mB 12 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 6486644 1480820 505552)) = 1 := by decide +kernel
theorem ldfB12 : LdFrac mB 12 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 6486644 1480820 505552 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB12
theorem cfA13 : midW mA 13 12 (P512.init 13 mA.T) (fun V => run1 0 288 146 50 13 OP11 ON11 V fun V => run0 0 288 146 50 13 OP01 ON01 V (cmpFrac mA 13 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 9084599 1153016 192443)) = 1 := by decide +kernel
theorem ldfA13 : LdFrac mA 13 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 9084599 1153016 192443 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA13
theorem cfB13 : midW mB 13 12 (P512.init 13 mB.T) (fun V => run1 1 313 171 50 13 OP12 ON12 V fun V => run0 1 313 171 50 13 OP02 ON02 V (cmpFrac mB 13 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 13302719 3020550 1042590)) = 1 := by decide +kernel
theorem ldfB13 : LdFrac mB 13 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 13302719 3020550 1042590 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB13
end PWE

-- === CodeWPFrac1 ===
/-! Fractional path tables, weighted middle code: loads 14 to 16. -/
namespace PWE
open P512E
theorem cfA14 : midW mA 14 12 (P512.init 14 mA.T) (fun V => run1 0 288 146 50 14 OP11 ON11 V fun V => run0 0 288 146 50 14 OP01 ON01 V (cmpFrac mA 14 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 18821469 2383012 404198)) = 1 := by decide +kernel
theorem ldfA14 : LdFrac mA 14 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 18821469 2383012 404198 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA14
theorem cfB14 : midW mB 14 12 (P512.init 14 mB.T) (fun V => run1 1 313 171 50 14 OP12 ON12 V fun V => run0 1 313 171 50 14 OP02 ON02 V (cmpFrac mB 14 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 26463214 5984355 2087845)) = 1 := by decide +kernel
theorem ldfB14 : LdFrac mB 14 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 26463214 5984355 2087845 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB14
theorem cfA15 : midW mA 15 12 (P512.init 15 mA.T) (fun V => run1 0 288 146 50 15 OP11 ON11 V fun V => run0 0 288 146 50 15 OP01 ON01 V (cmpFrac mA 15 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 37851613 4784638 824037)) = 1 := by decide +kernel
theorem ldfA15 : LdFrac mA 15 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 37851613 4784638 824037 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA15
theorem cfB15 : midW mB 15 12 (P512.init 15 mB.T) (fun V => run1 1 313 171 50 15 OP12 ON12 V fun V => run0 1 313 171 50 15 OP02 ON02 V (cmpFrac mB 15 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 51212235 11547486 4071347)) = 1 := by decide +kernel
theorem ldfB15 : LdFrac mB 15 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 51212235 11547486 4071347 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB15
theorem cfA16 : midW mA 16 12 (P512.init 16 mA.T) (fun V => run1 0 288 146 50 16 OP11 ON11 V fun V => run0 0 288 146 50 16 OP01 ON01 V (cmpFrac mA 16 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 74102631 9358346 1635357)) = 1 := by decide +kernel
theorem ldfA16 : LdFrac mA 16 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 74102631 9358346 1635357 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA16
theorem cfB16 : midW mB 16 12 (P512.init 16 mB.T) (fun V => run1 1 313 171 50 16 OP12 ON12 V fun V => run0 1 313 171 50 16 OP02 ON02 V (cmpFrac mB 16 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 96645664 21751707 7749094)) = 1 := by decide +kernel
theorem ldfB16 : LdFrac mB 16 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 96645664 21751707 7749094 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB16
end PWE
