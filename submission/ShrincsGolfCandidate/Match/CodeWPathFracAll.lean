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

def HcFrac : List (List Nat) := [[0, 0, 21, 200, 1081, 4437, 15309, 46735, 130123, 336900, 821952, 1907682, 4241719, 9084599, 18821469, 37851613, 74102631, 141558732, 264407845, 483732838, 868143446, 1530430201, 2653305486, 4528695727, 7617018712, 12635628792, 20689415341, 33461757755, 53491145112],
  [0, 0, 4, 31, 155, 611, 2058, 6184, 17014, 43649, 105730, 244007, 540164, 1153016, 2383012, 4784638, 9358346, 17872179, 33391439, 61136990, 109855340, 193975057, 336956340, 576429836, 971988878, 1616875840, 2655326998, 4308063125, 6909402547],
  [0, 0, 1, 6, 23, 88, 298, 913, 2571, 6748, 16698, 39306, 88623, 192443, 404198, 824037, 1635357, 3166950, 5996833, 11122913, 20239208, 36176555, 63596339, 110068833, 187729468, 315794434, 524341001, 859931559, 1393901028]]
def LcFrac : List (List Nat) := [[0, 1, 103, 721, 3193, 11292, 34688, 96453, 248531, 602338, 1387105, 3057518, 6486644, 13302719, 26463214, 51212235, 96645664, 178223098, 321731321, 569440100, 989523558, 1690283269, 2841347002, 4704887120, 7681078811, 12373594339, 19683024242, 30938878937, 48084440920],
  [0, 1, 29, 191, 817, 2819, 8486, 23195, 58912, 141050, 321524, 702773, 1480820, 3020550, 5984355, 11547486, 21751707, 40075913, 72341835, 128129800, 222960479, 381612408, 643103745, 1068085411, 1749691602, 2829298245, 4519183321, 7134806890, 11140385949],
  [0, 1, 9, 57, 249, 874, 2677, 7435, 19155, 46474, 107262, 237227, 505552, 1042590, 2087845, 4071347, 7749094, 14424455, 26304224, 47062455, 82720631, 143003267, 243399564, 408261779, 675409693, 1102901119, 1778887988, 2835828332, 4470794849]]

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
