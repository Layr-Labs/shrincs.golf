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
/-! Merged fractional path tables (moment 1, loads 17..28). -/
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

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
