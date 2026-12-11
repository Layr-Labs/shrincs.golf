import ShrincsGolfCandidate.Match.CodeWP17a
import ShrincsGolfCandidate.Match.CodeWPathFracTab
import ShrincsGolfCandidate.Match.CodeWP19a
import ShrincsGolfCandidate.Match.CodeWP21a
import ShrincsGolfCandidate.Match.CodeWP22a
import ShrincsGolfCandidate.Match.CodeWP23a
import ShrincsGolfCandidate.Match.CodeWP24a
import ShrincsGolfCandidate.Match.CodeWP25a
import ShrincsGolfCandidate.Match.CodeWP26a
import ShrincsGolfCandidate.Match.CodeWP27a
import ShrincsGolfCandidate.Match.CodeWP28a
import ShrincsGolfCandidate.Match.CodeWP17b
import ShrincsGolfCandidate.Match.CodeWP19b
import ShrincsGolfCandidate.Match.CodeWP21b
import ShrincsGolfCandidate.Match.CodeWP22b
import ShrincsGolfCandidate.Match.CodeWP23b
import ShrincsGolfCandidate.Match.CodeWP24b
import ShrincsGolfCandidate.Match.CodeWP25b
import ShrincsGolfCandidate.Match.CodeWP26b
import ShrincsGolfCandidate.Match.CodeWP27b
import ShrincsGolfCandidate.Match.CodeWP28b
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

-- === CodeWPFracA ===
/-! Merged fractional path tables (moment 1, loads 17..28). -/

-- === CodeWPFrac17a ===
namespace PWE
open P512E
theorem cfA17 : run0 0 288 146 50 17 OP01 ON01 NA17 (cmpFrac mA 17 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 141558732 17872179 3166950) = 1 := by decide +kernel
theorem ldfA17 : LdFrac mA 17 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 141558732 17872179 3166950 := ld1Frac okA (by decide) hD_frac ht_frac NA17a ot0.1 cfA17
theorem cfA18 : run0 0 288 146 50 18 OP01 ON01 NA18 (cmpFrac mA 18 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 264407845 33391439 5996833) = 1 := by decide +kernel
theorem ldfA18 : LdFrac mA 18 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 264407845 33391439 5996833 := ld1Frac okA (by decide) hD_frac ht_frac NA18a ot0.1 cfA18
end PWE

-- === CodeWPFrac19a ===
namespace PWE
open P512E
theorem cfA19 : run0 0 288 146 50 19 OP01 ON01 NA19 (cmpFrac mA 19 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 483732838 61136990 11122913) = 1 := by decide +kernel
theorem ldfA19 : LdFrac mA 19 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 483732838 61136990 11122913 := ld1Frac okA (by decide) hD_frac ht_frac NA19a ot0.1 cfA19
theorem cfA20 : run0 0 288 146 50 20 OP01 ON01 NA20 (cmpFrac mA 20 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 868143446 109855340 20239208) = 1 := by decide +kernel
theorem ldfA20 : LdFrac mA 20 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 868143446 109855340 20239208 := ld1Frac okA (by decide) hD_frac ht_frac NA20a ot0.1 cfA20
end PWE

-- === CodeWPFrac21a ===
namespace PWE
open P512E
theorem cfA21 : run0 0 288 146 50 21 OP01 ON01 NA21 (cmpFrac mA 21 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1530430201 193975057 36176555) = 1 := by decide +kernel
theorem ldfA21 : LdFrac mA 21 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1530430201 193975057 36176555 := ld1Frac okA (by decide) hD_frac ht_frac NA21a ot0.1 cfA21
end PWE

-- === CodeWPFrac22a ===
namespace PWE
open P512E
theorem cfA22 : run0 0 288 146 50 22 OP01 ON01 NA22 (cmpFrac mA 22 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 2653305486 336956340 63596339) = 1 := by decide +kernel
theorem ldfA22 : LdFrac mA 22 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 2653305486 336956340 63596339 := ld1Frac okA (by decide) hD_frac ht_frac NA22a ot0.1 cfA22
end PWE

-- === CodeWPFrac23a ===
namespace PWE
open P512E
theorem cfA23 : run0 0 288 146 50 23 OP01 ON01 NA23 (cmpFrac mA 23 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4528695727 576429836 110068833) = 1 := by decide +kernel
theorem ldfA23 : LdFrac mA 23 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4528695727 576429836 110068833 := ld1Frac okA (by decide) hD_frac ht_frac NA23a ot0.1 cfA23
end PWE

-- === CodeWPFrac24a ===
namespace PWE
open P512E
theorem cfA24 : rk0 0 288 50 24 JA24 NA24 (cmpFrac mA 24 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 7617018712 971988878 187729468) = 1 := by decide +kernel
theorem ldfA24 : LdFrac mA 24 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 7617018712 971988878 187729468 := ld1Frac okA (by decide) hD_frac ht_frac NA24a ot0.1 (run0_cut JA24c cfA24)
end PWE

-- === CodeWPFrac25a ===
namespace PWE
open P512E
theorem cfA25 : rk0 0 288 50 25 JA25 NA25 (cmpFrac mA 25 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 12635628792 1616875840 315794434) = 1 := by decide +kernel
theorem ldfA25 : LdFrac mA 25 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 12635628792 1616875840 315794434 := ld1Frac okA (by decide) hD_frac ht_frac NA25a ot0.1 (run0_cut JA25c cfA25)
end PWE

-- === CodeWPFrac26a ===
namespace PWE
open P512E
theorem cfA26 : rk0 0 288 50 26 JA26 NA26 (cmpFrac mA 26 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 20689415341 2655326998 524341001) = 1 := by decide +kernel
theorem ldfA26 : LdFrac mA 26 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 20689415341 2655326998 524341001 := ld1Frac okA (by decide) hD_frac ht_frac NA26a ot0.1 (run0_cut JA26c cfA26)
end PWE

-- === CodeWPFrac27a ===
namespace PWE
open P512E
theorem cfA27 : rk0 0 288 50 27 JA27 NA27 (cmpFrac mA 27 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 33461757755 4308063125 859931559) = 1 := by decide +kernel
theorem ldfA27 : LdFrac mA 27 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 33461757755 4308063125 859931559 := ld1Frac okA (by decide) hD_frac ht_frac NA27a ot0.1 (run0_cut JA27c cfA27)
end PWE

-- === CodeWPFrac28a ===
namespace PWE
open P512E
theorem cfA28 : rk0 0 288 50 28 JA28 NA28 (cmpFrac mA 28 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 53491145112 6909402547 1393901028) = 1 := by decide +kernel
theorem ldfA28 : LdFrac mA 28 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 53491145112 6909402547 1393901028 := ld1Frac okA (by decide) hD_frac ht_frac NA28a ot0.1 (run0_cut JA28c cfA28)
end PWE

-- === CodeWPFracB ===
/-! Merged fractional path tables (moment 2, loads 17..28). -/

-- === CodeWPFrac17b ===
namespace PWE
open P512E
theorem cfB17 : run0 1 313 171 50 17 OP02 ON02 NB17 (cmpFrac mB 17 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 178223098 40075913 14424455) = 1 := by decide +kernel
theorem ldfB17 : LdFrac mB 17 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 178223098 40075913 14424455 := ld1Frac okB (by decide) hD_frac ht_frac NB17a ot0.2 cfB17
theorem cfB18 : run0 1 313 171 50 18 OP02 ON02 NB18 (cmpFrac mB 18 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 321731321 72341835 26304224) = 1 := by decide +kernel
theorem ldfB18 : LdFrac mB 18 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 321731321 72341835 26304224 := ld1Frac okB (by decide) hD_frac ht_frac NB18a ot0.2 cfB18
end PWE

-- === CodeWPFrac19b ===
namespace PWE
open P512E
theorem cfB19 : run0 1 313 171 50 19 OP02 ON02 NB19 (cmpFrac mB 19 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 569440100 128129800 47062455) = 1 := by decide +kernel
theorem ldfB19 : LdFrac mB 19 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 569440100 128129800 47062455 := ld1Frac okB (by decide) hD_frac ht_frac NB19a ot0.2 cfB19
theorem cfB20 : run0 1 313 171 50 20 OP02 ON02 NB20 (cmpFrac mB 20 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 989523558 222960479 82720631) = 1 := by decide +kernel
theorem ldfB20 : LdFrac mB 20 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 989523558 222960479 82720631 := ld1Frac okB (by decide) hD_frac ht_frac NB20a ot0.2 cfB20
end PWE

-- === CodeWPFrac21b ===
namespace PWE
open P512E
theorem cfB21 : run0 1 313 171 50 21 OP02 ON02 NB21 (cmpFrac mB 21 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1690283269 381612408 143003267) = 1 := by decide +kernel
theorem ldfB21 : LdFrac mB 21 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1690283269 381612408 143003267 := ld1Frac okB (by decide) hD_frac ht_frac NB21a ot0.2 cfB21
end PWE

-- === CodeWPFrac22b ===
namespace PWE
open P512E
theorem cfB22 : run0 1 313 171 50 22 OP02 ON02 NB22 (cmpFrac mB 22 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 2841347002 643103745 243399564) = 1 := by decide +kernel
theorem ldfB22 : LdFrac mB 22 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 2841347002 643103745 243399564 := ld1Frac okB (by decide) hD_frac ht_frac NB22a ot0.2 cfB22
end PWE

-- === CodeWPFrac23b ===
namespace PWE
open P512E
theorem cfB23 : run0 1 313 171 50 23 OP02 ON02 NB23 (cmpFrac mB 23 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4704887120 1068085411 408261779) = 1 := by decide +kernel
theorem ldfB23 : LdFrac mB 23 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4704887120 1068085411 408261779 := ld1Frac okB (by decide) hD_frac ht_frac NB23a ot0.2 cfB23
end PWE

-- === CodeWPFrac24b ===
namespace PWE
open P512E
theorem cfB24 : rk0 1 313 50 24 JB24 NB24 (cmpFrac mB 24 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 7681078811 1749691602 675409693) = 1 := by decide +kernel
theorem ldfB24 : LdFrac mB 24 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 7681078811 1749691602 675409693 := ld1Frac okB (by decide) hD_frac ht_frac NB24a ot0.2 (run0_cut JB24c cfB24)
end PWE

-- === CodeWPFrac25b ===
namespace PWE
open P512E
theorem cfB25 : rk0 1 313 50 25 JB25 NB25 (cmpFrac mB 25 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 12373594339 2829298245 1102901119) = 1 := by decide +kernel
theorem ldfB25 : LdFrac mB 25 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 12373594339 2829298245 1102901119 := ld1Frac okB (by decide) hD_frac ht_frac NB25a ot0.2 (run0_cut JB25c cfB25)
end PWE

-- === CodeWPFrac26b ===
namespace PWE
open P512E
theorem cfB26 : rk0 1 313 50 26 JB26 NB26 (cmpFrac mB 26 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 19683024242 4519183321 1778887988) = 1 := by decide +kernel
theorem ldfB26 : LdFrac mB 26 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 19683024242 4519183321 1778887988 := ld1Frac okB (by decide) hD_frac ht_frac NB26a ot0.2 (run0_cut JB26c cfB26)
end PWE

-- === CodeWPFrac27b ===
namespace PWE
open P512E
theorem cfB27 : rk0 1 313 50 27 JB27 NB27 (cmpFrac mB 27 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 30938878937 7134806890 2835828332) = 1 := by decide +kernel
theorem ldfB27 : LdFrac mB 27 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 30938878937 7134806890 2835828332 := ld1Frac okB (by decide) hD_frac ht_frac NB27a ot0.2 (run0_cut JB27c cfB27)
end PWE

-- === CodeWPFrac28b ===
namespace PWE
open P512E
theorem cfB28 : rk0 1 313 50 28 JB28 NB28 (cmpFrac mB 28 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 48084440920 11140385949 4470794849) = 1 := by decide +kernel
theorem ldfB28 : LdFrac mB 28 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 48084440920 11140385949 4470794849 := ld1Frac okB (by decide) hD_frac ht_frac NB28a ot0.2 (run0_cut JB28c cfB28)
end PWE
