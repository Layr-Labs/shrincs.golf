import ShrincsGolfCandidate.Match.CodeWSheet
import ShrincsGolfCandidate.Match.CodeWPathFracTab
import ShrincsGolfCandidate.Match.CodeWP0
import ShrincsGolfCandidate.Match.CodeWPFrac0
import ShrincsGolfCandidate.Match.CodeWPFrac1
import ShrincsGolfCandidate.Match.CodeWPFracA
import ShrincsGolfCandidate.Match.CodeWPFracB
/-! # All fractional path tables (`CodeWPathFracAll.lean`): loads 0..1 binary (`CodeWP0`), loads 2..28 fractional (`CodeWPFrac*`). -/
namespace PWF
open ShrincsGolfCandidate.CodeW

def HcFrac : List (List Nat) := [[0, 0, 15, 152, 854, 3617, 12771, 39686, 112054, 293416, 722560, 1690153, 3783113, 8148993, 16967821, 34274851, 67365001, 129143929, 241993673, 444023592, 799023446, 1412084604, 2453789782, 4197202444, 7073763912, 11756829119, 19285205585, 31244053109, 50027309386],
  [0, 0, 3, 23, 118, 479, 1648, 5041, 14075, 36554, 89461, 208293, 464642, 998484, 2075929, 4190283, 8235220, 15795960, 29630288, 54450326, 98173880, 173899138, 302979575, 519752516, 878725444, 1465376842, 2412219917, 3922457282, 6304486853],
  [0, 0, 1, 5, 18, 68, 233, 728, 2086, 5554, 13916, 33116, 75379, 165059, 349270, 716814, 1431137, 2786623, 5303012, 9881133, 18055807, 32400605, 57166870, 99279758, 169872171, 286620363, 477262185, 784843186, 1275464035]]
def LcFrac : List (List Nat) := [[0, 1, 96, 689, 3106, 11122, 34484, 96553, 250150, 608957, 1407592, 3112747, 6622940, 13618154, 27157387, 52677819, 99632427, 184124924, 333077759, 590721709, 1028552657, 1760399810, 2964938676, 4918924959, 8045703728, 12985265957, 20694414184, 32588627284, 50741190295],
  [0, 1, 26, 178, 773, 2693, 8173, 22492, 57450, 138221, 316428, 694307, 1468160, 3004590, 5971206, 11556123, 21829578, 40329173, 72991602, 129613390, 226108459, 387950711, 655357993, 1091006429, 1791382838, 2903315818, 4647809082, 7354079617, 11507736246],
  [0, 1, 8, 53, 234, 833, 2575, 7211, 18712, 45678, 105994, 235554, 504178, 1043912, 2098221, 4105719, 7839950, 14638643, 26773474, 48037375, 84663968, 146747623, 250409052, 421058596, 698258457, 1142890538, 1847617093, 2952001518, 4664167626]]

/-- Loads `q ≤ 1` (100% light, from cached `CodeWP0`). -/
theorem all01 : ∀ q ≤ 1,
    PathLe 16 q (Sheet.at2 HcFrac 0 q / 2 ^ 140) (Sheet.at2 LcFrac 0 q / 2 ^ 165) ∧
    PathLe 32 q (Sheet.at2 HcFrac 1 q / 2 ^ 140) (Sheet.at2 LcFrac 1 q / 2 ^ 165) ∧
    PathLe 64 q (Sheet.at2 HcFrac 2 q / 2 ^ 140) (Sheet.at2 LcFrac 2 q / 2 ^ 165) := by
  intro q hq
  interval_cases q
  · exact path3 PWE.ldA0 PWE.ldB0
  · exact path3 PWE.ldA1 PWE.ldB1

/-- Loads `2 ≤ q ≤ 28` (fractional per-score-bin split with locked `w0, w1, w2`). -/
theorem all28_frac : ∀ q, 2 ≤ q → q ≤ 28 →
    PathLeFrac c16 w0 q (Sheet.at2 HcFrac 0 q / 2 ^ 140) (Sheet.at2 LcFrac 0 q / 2 ^ 165) ∧
    PathLeFrac c32 w1 q (Sheet.at2 HcFrac 1 q / 2 ^ 140) (Sheet.at2 LcFrac 1 q / 2 ^ 165) ∧
    PathLeFrac c64 w2 q (Sheet.at2 HcFrac 2 q / 2 ^ 140) (Sheet.at2 LcFrac 2 q / 2 ^ 165) := by
  intro q hlo hhi
  interval_cases q
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA2 PWE.ldfB2
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA3 PWE.ldfB3
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA4 PWE.ldfB4
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA5 PWE.ldfB5
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA6 PWE.ldfB6
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA7 PWE.ldfB7
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA8 PWE.ldfB8
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA9 PWE.ldfB9
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA10 PWE.ldfB10
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA11 PWE.ldfB11
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA12 PWE.ldfB12
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA13 PWE.ldfB13
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA14 PWE.ldfB14
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA15 PWE.ldfB15
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA16 PWE.ldfB16
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA17 PWE.ldfB17
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA18 PWE.ldfB18
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA19 PWE.ldfB19
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA20 PWE.ldfB20
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA21 PWE.ldfB21
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA22 PWE.ldfB22
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA23 PWE.ldfB23
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA24 PWE.ldfB24
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA25 PWE.ldfB25
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA26 PWE.ldfB26
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA27 PWE.ldfB27
  · exact pathFrac3 PWE.hD_frac PWE.ht_frac PWE.hb_frac PWE.ldfA28 PWE.ldfB28

/-- Bridge to any external `Hc/Lc` literal table (e.g. `CodeWSheetSplit.Hc / Lc`) via `rfl`. -/
theorem all01_of_eq {Hc Lc : List (List Nat)} (hH : Hc = HcFrac) (hL : Lc = LcFrac) : ∀ q ≤ 1,
    PathLe 16 q (Sheet.at2 Hc 0 q / 2 ^ 140) (Sheet.at2 Lc 0 q / 2 ^ 165) ∧
    PathLe 32 q (Sheet.at2 Hc 1 q / 2 ^ 140) (Sheet.at2 Lc 1 q / 2 ^ 165) ∧
    PathLe 64 q (Sheet.at2 Hc 2 q / 2 ^ 140) (Sheet.at2 Lc 2 q / 2 ^ 165) := by
  subst hH; subst hL; exact all01

theorem all28_frac_of_eq {Hc Lc : List (List Nat)} (hH : Hc = HcFrac) (hL : Lc = LcFrac) : ∀ q, 2 ≤ q → q ≤ 28 →
    PathLeFrac c16 w0 q (Sheet.at2 Hc 0 q / 2 ^ 140) (Sheet.at2 Lc 0 q / 2 ^ 165) ∧
    PathLeFrac c32 w1 q (Sheet.at2 Hc 1 q / 2 ^ 140) (Sheet.at2 Lc 1 q / 2 ^ 165) ∧
    PathLeFrac c64 w2 q (Sheet.at2 Hc 2 q / 2 ^ 140) (Sheet.at2 Lc 2 q / 2 ^ 165) := by
  subst hH; subst hL; exact all28_frac

/-- Combined summary theorem for `U = 16, 32, 64` across `q ≤ 28`. -/
theorem table_pathFrac_all :
    (∀ q ≤ 1, PathLe 16 q (Sheet.at2 HcFrac 0 q / 2 ^ 140) (Sheet.at2 LcFrac 0 q / 2 ^ 165) ∧
              PathLe 32 q (Sheet.at2 HcFrac 1 q / 2 ^ 140) (Sheet.at2 LcFrac 1 q / 2 ^ 165) ∧
              PathLe 64 q (Sheet.at2 HcFrac 2 q / 2 ^ 140) (Sheet.at2 LcFrac 2 q / 2 ^ 165)) ∧
    (∀ q, 2 ≤ q → q ≤ 28 → PathLeFrac c16 w0 q (Sheet.at2 HcFrac 0 q / 2 ^ 140) (Sheet.at2 LcFrac 0 q / 2 ^ 165) ∧
                           PathLeFrac c32 w1 q (Sheet.at2 HcFrac 1 q / 2 ^ 140) (Sheet.at2 LcFrac 1 q / 2 ^ 165) ∧
                           PathLeFrac c64 w2 q (Sheet.at2 HcFrac 2 q / 2 ^ 140) (Sheet.at2 LcFrac 2 q / 2 ^ 165)) :=
  ⟨all01, all28_frac⟩

end PWF
