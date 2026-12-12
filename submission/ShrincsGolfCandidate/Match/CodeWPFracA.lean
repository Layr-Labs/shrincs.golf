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
theorem cfA17 : run0 0 288 146 50 17 OP01 ON01 NA17 (cmpFrac mA 17 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 129143929 15795960 2786623) = 1 := by decide +kernel
theorem ldfA17 : LdFrac mA 17 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 129143929 15795960 2786623 := ld1Frac okA (by decide) hD_frac ht_frac NA17a ot0.1 cfA17
theorem cfA18 : run0 0 288 146 50 18 OP01 ON01 NA18 (cmpFrac mA 18 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 241993673 29630288 5303012) = 1 := by decide +kernel
theorem ldfA18 : LdFrac mA 18 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 241993673 29630288 5303012 := ld1Frac okA (by decide) hD_frac ht_frac NA18a ot0.1 cfA18
end PWE

-- === CodeWPFrac19a ===
namespace PWE
open P512E
theorem cfA19 : run0 0 288 146 50 19 OP01 ON01 NA19 (cmpFrac mA 19 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 444023592 54450326 9881133) = 1 := by decide +kernel
theorem ldfA19 : LdFrac mA 19 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 444023592 54450326 9881133 := ld1Frac okA (by decide) hD_frac ht_frac NA19a ot0.1 cfA19
theorem cfA20 : run0 0 288 146 50 20 OP01 ON01 NA20 (cmpFrac mA 20 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 799023446 98173880 18055807) = 1 := by decide +kernel
theorem ldfA20 : LdFrac mA 20 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 799023446 98173880 18055807 := ld1Frac okA (by decide) hD_frac ht_frac NA20a ot0.1 cfA20
end PWE

-- === CodeWPFrac21a ===
namespace PWE
open P512E
theorem cfA21 : run0 0 288 146 50 21 OP01 ON01 NA21 (cmpFrac mA 21 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1412084604 173899138 32400605) = 1 := by decide +kernel
theorem ldfA21 : LdFrac mA 21 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 1412084604 173899138 32400605 := ld1Frac okA (by decide) hD_frac ht_frac NA21a ot0.1 cfA21
end PWE

-- === CodeWPFrac22a ===
namespace PWE
open P512E
theorem cfA22 : run0 0 288 146 50 22 OP01 ON01 NA22 (cmpFrac mA 22 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 2453789782 302979575 57166870) = 1 := by decide +kernel
theorem ldfA22 : LdFrac mA 22 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 2453789782 302979575 57166870 := ld1Frac okA (by decide) hD_frac ht_frac NA22a ot0.1 cfA22
end PWE

-- === CodeWPFrac23a ===
namespace PWE
open P512E
theorem cfA23 : run0 0 288 146 50 23 OP01 ON01 NA23 (cmpFrac mA 23 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4197202444 519752516 99279758) = 1 := by decide +kernel
theorem ldfA23 : LdFrac mA 23 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 4197202444 519752516 99279758 := ld1Frac okA (by decide) hD_frac ht_frac NA23a ot0.1 cfA23
end PWE

-- === CodeWPFrac24a ===
namespace PWE
open P512E
theorem cfA24 : rk0 0 288 50 24 JA24 NA24 (cmpFrac mA 24 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 7073763912 878725444 169872171) = 1 := by decide +kernel
theorem ldfA24 : LdFrac mA 24 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 7073763912 878725444 169872171 := ld1Frac okA (by decide) hD_frac ht_frac NA24a ot0.1 (run0_cut JA24c cfA24)
end PWE

-- === CodeWPFrac25a ===
namespace PWE
open P512E
theorem cfA25 : rk0 0 288 50 25 JA25 NA25 (cmpFrac mA 25 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 11756829119 1465376842 286620363) = 1 := by decide +kernel
theorem ldfA25 : LdFrac mA 25 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 11756829119 1465376842 286620363 := ld1Frac okA (by decide) hD_frac ht_frac NA25a ot0.1 (run0_cut JA25c cfA25)
end PWE

-- === CodeWPFrac26a ===
namespace PWE
open P512E
theorem cfA26 : rk0 0 288 50 26 JA26 NA26 (cmpFrac mA 26 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 19285205585 2412219917 477262185) = 1 := by decide +kernel
theorem ldfA26 : LdFrac mA 26 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 19285205585 2412219917 477262185 := ld1Frac okA (by decide) hD_frac ht_frac NA26a ot0.1 (run0_cut JA26c cfA26)
end PWE

-- === CodeWPFrac27a ===
namespace PWE
open P512E
theorem cfA27 : rk0 0 288 50 27 JA27 NA27 (cmpFrac mA 27 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 31244053109 3922457282 784843186) = 1 := by decide +kernel
theorem ldfA27 : LdFrac mA 27 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 31244053109 3922457282 784843186 := ld1Frac okA (by decide) hD_frac ht_frac NA27a ot0.1 (run0_cut JA27c cfA27)
end PWE

-- === CodeWPFrac28a ===
namespace PWE
open P512E
theorem cfA28 : rk0 0 288 50 28 JA28 NA28 (cmpFrac mA 28 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 50027309386 6304486853 1275464035) = 1 := by decide +kernel
theorem ldfA28 : LdFrac mA 28 D_FRAC T0_0 T0_1 T0_2 BS0 BS1 BS2 50027309386 6304486853 1275464035 := ld1Frac okA (by decide) hD_frac ht_frac NA28a ot0.1 (run0_cut JA28c cfA28)
end PWE
