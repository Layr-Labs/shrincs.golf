import ShrincsGolfCandidate.Match.CodeWP17b
import ShrincsGolfCandidate.Match.CodeWPathFracTab
import ShrincsGolfCandidate.Match.CodeWP19b
import ShrincsGolfCandidate.Match.CodeWP21b
import ShrincsGolfCandidate.Match.CodeWP22b
import ShrincsGolfCandidate.Match.CodeWP23b
import ShrincsGolfCandidate.Match.CodeWP24b
import ShrincsGolfCandidate.Match.CodeWP25b
import ShrincsGolfCandidate.Match.CodeWP26b
import ShrincsGolfCandidate.Match.CodeWP27b
import ShrincsGolfCandidate.Match.CodeWP28b
/-! Merged fractional path tables (moment 2, loads 17..28). -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

-- === CodeWPFrac17b ===
namespace PWE
open P512E
theorem cfB17 : run0 1 313 171 50 17 OP02 ON02 NB17 (cmpFrac mB 17 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 184124924 40329173 14638643) = 1 := by decide +kernel
theorem ldfB17 : LdFrac mB 17 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 184124924 40329173 14638643 := ld1Frac okB (by decide) hD_frac ht_frac NB17a ot0.2 cfB17
theorem cfB18 : run0 1 313 171 50 18 OP02 ON02 NB18 (cmpFrac mB 18 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 333077759 72991602 26773474) = 1 := by decide +kernel
theorem ldfB18 : LdFrac mB 18 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 333077759 72991602 26773474 := ld1Frac okB (by decide) hD_frac ht_frac NB18a ot0.2 cfB18
end PWE

-- === CodeWPFrac19b ===
namespace PWE
open P512E
theorem cfB19 : run0 1 313 171 50 19 OP02 ON02 NB19 (cmpFrac mB 19 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 590721709 129613390 48037375) = 1 := by decide +kernel
theorem ldfB19 : LdFrac mB 19 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 590721709 129613390 48037375 := ld1Frac okB (by decide) hD_frac ht_frac NB19a ot0.2 cfB19
theorem cfB20 : run0 1 313 171 50 20 OP02 ON02 NB20 (cmpFrac mB 20 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1028552657 226108459 84663968) = 1 := by decide +kernel
theorem ldfB20 : LdFrac mB 20 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1028552657 226108459 84663968 := ld1Frac okB (by decide) hD_frac ht_frac NB20a ot0.2 cfB20
end PWE

-- === CodeWPFrac21b ===
namespace PWE
open P512E
theorem cfB21 : run0 1 313 171 50 21 OP02 ON02 NB21 (cmpFrac mB 21 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1760399810 387950711 146747623) = 1 := by decide +kernel
theorem ldfB21 : LdFrac mB 21 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1760399810 387950711 146747623 := ld1Frac okB (by decide) hD_frac ht_frac NB21a ot0.2 cfB21
end PWE

-- === CodeWPFrac22b ===
namespace PWE
open P512E
theorem cfB22 : run0 1 313 171 50 22 OP02 ON02 NB22 (cmpFrac mB 22 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 2964938676 655357993 250409052) = 1 := by decide +kernel
theorem ldfB22 : LdFrac mB 22 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 2964938676 655357993 250409052 := ld1Frac okB (by decide) hD_frac ht_frac NB22a ot0.2 cfB22
end PWE

-- === CodeWPFrac23b ===
namespace PWE
open P512E
theorem cfB23 : run0 1 313 171 50 23 OP02 ON02 NB23 (cmpFrac mB 23 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4918924959 1091006429 421058596) = 1 := by decide +kernel
theorem ldfB23 : LdFrac mB 23 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4918924959 1091006429 421058596 := ld1Frac okB (by decide) hD_frac ht_frac NB23a ot0.2 cfB23
end PWE

-- === CodeWPFrac24b ===
namespace PWE
open P512E
theorem cfB24 : rk0 1 313 50 24 JB24 NB24 (cmpFrac mB 24 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 8045703728 1791382838 698258457) = 1 := by decide +kernel
theorem ldfB24 : LdFrac mB 24 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 8045703728 1791382838 698258457 := ld1Frac okB (by decide) hD_frac ht_frac NB24a ot0.2 (run0_cut JB24c cfB24)
end PWE

-- === CodeWPFrac25b ===
namespace PWE
open P512E
theorem cfB25 : rk0 1 313 50 25 JB25 NB25 (cmpFrac mB 25 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 12985265957 2903315818 1142890538) = 1 := by decide +kernel
theorem ldfB25 : LdFrac mB 25 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 12985265957 2903315818 1142890538 := ld1Frac okB (by decide) hD_frac ht_frac NB25a ot0.2 (run0_cut JB25c cfB25)
end PWE

-- === CodeWPFrac26b ===
namespace PWE
open P512E
theorem cfB26 : rk0 1 313 50 26 JB26 NB26 (cmpFrac mB 26 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 20694414184 4647809082 1847617093) = 1 := by decide +kernel
theorem ldfB26 : LdFrac mB 26 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 20694414184 4647809082 1847617093 := ld1Frac okB (by decide) hD_frac ht_frac NB26a ot0.2 (run0_cut JB26c cfB26)
end PWE

-- === CodeWPFrac27b ===
namespace PWE
open P512E
theorem cfB27 : rk0 1 313 50 27 JB27 NB27 (cmpFrac mB 27 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 32588627284 7354079617 2952001518) = 1 := by decide +kernel
theorem ldfB27 : LdFrac mB 27 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 32588627284 7354079617 2952001518 := ld1Frac okB (by decide) hD_frac ht_frac NB27a ot0.2 (run0_cut JB27c cfB27)
end PWE

-- === CodeWPFrac28b ===
namespace PWE
open P512E
theorem cfB28 : rk0 1 313 50 28 JB28 NB28 (cmpFrac mB 28 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 50741190295 11507736246 4664167626) = 1 := by decide +kernel
theorem ldfB28 : LdFrac mB 28 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 50741190295 11507736246 4664167626 := ld1Frac okB (by decide) hD_frac ht_frac NB28a ot0.2 (run0_cut JB28c cfB28)
end PWE
