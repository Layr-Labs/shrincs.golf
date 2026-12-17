import ShrincsGolfCandidate.Match.CodeWPathCut
import ShrincsGolfCandidate.Match.CodeWPathFracTab
/-! Fractional path tables, weighted middle code: loads 14 to 16. -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
namespace PWE
open P512E
theorem cfA14 : midW mA 14 12 (P512.init 14 mA.T) (fun V => run1 0 288 146 50 14 OP11 ON11 V fun V => run0 0 288 146 50 14 OP01 ON01 V (cmpFrac mA 14 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 16967821 2075929 349270)) = 1 := by decide +kernel
theorem ldfA14 : LdFrac mA 14 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 16967821 2075929 349270 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA14
theorem cfB14 : midW mB 14 12 (P512.init 14 mB.T) (fun V => run1 1 313 171 50 14 OP12 ON12 V fun V => run0 1 313 171 50 14 OP02 ON02 V (cmpFrac mB 14 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 27157387 5971206 2098221)) = 1 := by decide +kernel
theorem ldfB14 : LdFrac mB 14 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 27157387 5971206 2098221 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB14
theorem cfA15 : midW mA 15 12 (P512.init 15 mA.T) (fun V => run1 0 288 146 50 15 OP11 ON11 V fun V => run0 0 288 146 50 15 OP01 ON01 V (cmpFrac mA 15 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 34274851 4190283 716814)) = 1 := by decide +kernel
theorem ldfA15 : LdFrac mA 15 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 34274851 4190283 716814 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA15
theorem cfB15 : midW mB 15 12 (P512.init 15 mB.T) (fun V => run1 1 313 171 50 15 OP12 ON12 V fun V => run0 1 313 171 50 15 OP02 ON02 V (cmpFrac mB 15 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 52677819 11556123 4105719)) = 1 := by decide +kernel
theorem ldfB15 : LdFrac mB 15 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 52677819 11556123 4105719 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB15
theorem cfA16 : midW mA 16 12 (P512.init 16 mA.T) (fun V => run1 0 288 146 50 16 OP11 ON11 V fun V => run0 0 288 146 50 16 OP01 ON01 V (cmpFrac mA 16 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 67365001 8235220 1431137)) = 1 := by decide +kernel
theorem ldfA16 : LdFrac mA 16 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 67365001 8235220 1431137 := ld0Frac okA (by decide) hD_frac ht_frac ot1.1 ot0.1 cfA16
theorem cfB16 : midW mB 16 12 (P512.init 16 mB.T) (fun V => run1 1 313 171 50 16 OP12 ON12 V fun V => run0 1 313 171 50 16 OP02 ON02 V (cmpFrac mB 16 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 99632427 21829578 7839950)) = 1 := by decide +kernel
theorem ldfB16 : LdFrac mB 16 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 99632427 21829578 7839950 := ld0Frac okB (by decide) hD_frac ht_frac ot1.2 ot0.2 cfB16
end PWE
