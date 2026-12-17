import ShrincsGolfCandidate.Match.CodeWPathCut
import ShrincsGolfCandidate.Match.CodeWPathFracTab
/-! Fractional path tables, weighted middle code: loads 2 to 13. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cfA2 : midW mA 2 12 (P512.init 2 mA.T) (fun V => run1 0 288 146 50 2 OP11 ON11 V fun V => run0 0 288 146 50 2 OP01 ON01 V (cmpFrac mA 2 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 15 3 1)) = 1 := by decide +kernel
theorem ldfA2 : LdFrac mA 2 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 15 3 1 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA2
theorem cfB2 : midW mB 2 12 (P512.init 2 mB.T) (fun V => run1 1 313 171 50 2 OP12 ON12 V fun V => run0 1 313 171 50 2 OP02 ON02 V (cmpFrac mB 2 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 96 26 8)) = 1 := by decide +kernel
theorem ldfB2 : LdFrac mB 2 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 96 26 8 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB2
theorem cfA3 : midW mA 3 12 (P512.init 3 mA.T) (fun V => run1 0 288 146 50 3 OP11 ON11 V fun V => run0 0 288 146 50 3 OP01 ON01 V (cmpFrac mA 3 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 152 23 5)) = 1 := by decide +kernel
theorem ldfA3 : LdFrac mA 3 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 152 23 5 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA3
theorem cfB3 : midW mB 3 12 (P512.init 3 mB.T) (fun V => run1 1 313 171 50 3 OP12 ON12 V fun V => run0 1 313 171 50 3 OP02 ON02 V (cmpFrac mB 3 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 689 178 53)) = 1 := by decide +kernel
theorem ldfB3 : LdFrac mB 3 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 689 178 53 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB3
theorem cfA4 : midW mA 4 12 (P512.init 4 mA.T) (fun V => run1 0 288 146 50 4 OP11 ON11 V fun V => run0 0 288 146 50 4 OP01 ON01 V (cmpFrac mA 4 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 854 118 18)) = 1 := by decide +kernel
theorem ldfA4 : LdFrac mA 4 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 854 118 18 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA4
theorem cfB4 : midW mB 4 12 (P512.init 4 mB.T) (fun V => run1 1 313 171 50 4 OP12 ON12 V fun V => run0 1 313 171 50 4 OP02 ON02 V (cmpFrac mB 4 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3106 773 234)) = 1 := by decide +kernel
theorem ldfB4 : LdFrac mB 4 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3106 773 234 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB4
theorem cfA5 : midW mA 5 12 (P512.init 5 mA.T) (fun V => run1 0 288 146 50 5 OP11 ON11 V fun V => run0 0 288 146 50 5 OP01 ON01 V (cmpFrac mA 5 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3617 479 68)) = 1 := by decide +kernel
theorem ldfA5 : LdFrac mA 5 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3617 479 68 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA5
theorem cfB5 : midW mB 5 12 (P512.init 5 mB.T) (fun V => run1 1 313 171 50 5 OP12 ON12 V fun V => run0 1 313 171 50 5 OP02 ON02 V (cmpFrac mB 5 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 11122 2693 833)) = 1 := by decide +kernel
theorem ldfB5 : LdFrac mB 5 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 11122 2693 833 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB5
theorem cfA6 : midW mA 6 12 (P512.init 6 mA.T) (fun V => run1 0 288 146 50 6 OP11 ON11 V fun V => run0 0 288 146 50 6 OP01 ON01 V (cmpFrac mA 6 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 12771 1648 233)) = 1 := by decide +kernel
theorem ldfA6 : LdFrac mA 6 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 12771 1648 233 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA6
theorem cfB6 : midW mB 6 12 (P512.init 6 mB.T) (fun V => run1 1 313 171 50 6 OP12 ON12 V fun V => run0 1 313 171 50 6 OP02 ON02 V (cmpFrac mB 6 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 34484 8173 2575)) = 1 := by decide +kernel
theorem ldfB6 : LdFrac mB 6 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 34484 8173 2575 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB6
theorem cfA7 : midW mA 7 12 (P512.init 7 mA.T) (fun V => run1 0 288 146 50 7 OP11 ON11 V fun V => run0 0 288 146 50 7 OP01 ON01 V (cmpFrac mA 7 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 39686 5041 728)) = 1 := by decide +kernel
theorem ldfA7 : LdFrac mA 7 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 39686 5041 728 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA7
theorem cfB7 : midW mB 7 12 (P512.init 7 mB.T) (fun V => run1 1 313 171 50 7 OP12 ON12 V fun V => run0 1 313 171 50 7 OP02 ON02 V (cmpFrac mB 7 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 96553 22492 7211)) = 1 := by decide +kernel
theorem ldfB7 : LdFrac mB 7 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 96553 22492 7211 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB7
theorem cfA8 : midW mA 8 12 (P512.init 8 mA.T) (fun V => run1 0 288 146 50 8 OP11 ON11 V fun V => run0 0 288 146 50 8 OP01 ON01 V (cmpFrac mA 8 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 112054 14075 2086)) = 1 := by decide +kernel
theorem ldfA8 : LdFrac mA 8 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 112054 14075 2086 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA8
theorem cfB8 : midW mB 8 12 (P512.init 8 mB.T) (fun V => run1 1 313 171 50 8 OP12 ON12 V fun V => run0 1 313 171 50 8 OP02 ON02 V (cmpFrac mB 8 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 250150 57450 18712)) = 1 := by decide +kernel
theorem ldfB8 : LdFrac mB 8 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 250150 57450 18712 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB8
theorem cfA9 : midW mA 9 12 (P512.init 9 mA.T) (fun V => run1 0 288 146 50 9 OP11 ON11 V fun V => run0 0 288 146 50 9 OP01 ON01 V (cmpFrac mA 9 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 293416 36554 5554)) = 1 := by decide +kernel
theorem ldfA9 : LdFrac mA 9 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 293416 36554 5554 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA9
theorem cfB9 : midW mB 9 12 (P512.init 9 mB.T) (fun V => run1 1 313 171 50 9 OP12 ON12 V fun V => run0 1 313 171 50 9 OP02 ON02 V (cmpFrac mB 9 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 608957 138221 45678)) = 1 := by decide +kernel
theorem ldfB9 : LdFrac mB 9 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 608957 138221 45678 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB9
theorem cfA10 : midW mA 10 12 (P512.init 10 mA.T) (fun V => run1 0 288 146 50 10 OP11 ON11 V fun V => run0 0 288 146 50 10 OP01 ON01 V (cmpFrac mA 10 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 722560 89461 13916)) = 1 := by decide +kernel
theorem ldfA10 : LdFrac mA 10 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 722560 89461 13916 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA10
theorem cfB10 : midW mB 10 12 (P512.init 10 mB.T) (fun V => run1 1 313 171 50 10 OP12 ON12 V fun V => run0 1 313 171 50 10 OP02 ON02 V (cmpFrac mB 10 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1407592 316428 105994)) = 1 := by decide +kernel
theorem ldfB10 : LdFrac mB 10 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1407592 316428 105994 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB10
theorem cfA11 : midW mA 11 12 (P512.init 11 mA.T) (fun V => run1 0 288 146 50 11 OP11 ON11 V fun V => run0 0 288 146 50 11 OP01 ON01 V (cmpFrac mA 11 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1690153 208293 33116)) = 1 := by decide +kernel
theorem ldfA11 : LdFrac mA 11 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1690153 208293 33116 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA11
theorem cfB11 : midW mB 11 12 (P512.init 11 mB.T) (fun V => run1 1 313 171 50 11 OP12 ON12 V fun V => run0 1 313 171 50 11 OP02 ON02 V (cmpFrac mB 11 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3112747 694307 235554)) = 1 := by decide +kernel
theorem ldfB11 : LdFrac mB 11 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3112747 694307 235554 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB11
theorem cfA12 : midW mA 12 12 (P512.init 12 mA.T) (fun V => run1 0 288 146 50 12 OP11 ON11 V fun V => run0 0 288 146 50 12 OP01 ON01 V (cmpFrac mA 12 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3783113 464642 75379)) = 1 := by decide +kernel
theorem ldfA12 : LdFrac mA 12 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 3783113 464642 75379 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA12
theorem cfB12 : midW mB 12 12 (P512.init 12 mB.T) (fun V => run1 1 313 171 50 12 OP12 ON12 V fun V => run0 1 313 171 50 12 OP02 ON02 V (cmpFrac mB 12 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 6622940 1468160 504178)) = 1 := by decide +kernel
theorem ldfB12 : LdFrac mB 12 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 6622940 1468160 504178 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB12
theorem cfA13 : midW mA 13 12 (P512.init 13 mA.T) (fun V => run1 0 288 146 50 13 OP11 ON11 V fun V => run0 0 288 146 50 13 OP01 ON01 V (cmpFrac mA 13 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 8148993 998484 165059)) = 1 := by decide +kernel
theorem ldfA13 : LdFrac mA 13 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 8148993 998484 165059 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA13
theorem cfB13 : midW mB 13 12 (P512.init 13 mB.T) (fun V => run1 1 313 171 50 13 OP12 ON12 V fun V => run0 1 313 171 50 13 OP02 ON02 V (cmpFrac mB 13 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 13618154 3004590 1043912)) = 1 := by decide +kernel
theorem ldfB13 : LdFrac mB 13 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 13618154 3004590 1043912 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB13
end PWE
