-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 7, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R7
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 7 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,63,63,65,45,55,93,90,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485] [0,49853810000866,106853535090436083,528268394754525131,1113068766973709519,1741882558125604996,2350324251073376408,2910036072879492977] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734] [65536,52,65536,51,65538,65539,1,0,1,10,10,22,22,0,0,130,67,100,67,98,39,57,16,3,65537,41,75,65536,26,58,35,65,261884,65536,184410,184410,62,60,65,66,65,70,72,71,94,92,604219] [3,112512363270548,2192284311798791,10578509647570510,25194097321574274,45450102082711922,18568294310894623,3] [65538,51,65539,51,132873,82043,1,0,3,39,37,29,0,40,17,169,99,130,97,126,40,60,16,3,604219,46,75,88203,27,58,36,65,261884,89162,149942,343056,65,60,71,72,69,79,83,80,94,89,393697] [2,261715474709029,3655625876988279,14377313503027990,32027107458704091,60497906020834820,34829869706178496,2] [132873,52,82043,54,140678,74424,0,1,2,38,36,29,28,37,40,180,101,132,97,126,39,59,16,3,393697,42,75,83116,27,58,35,73,261884,82557,154440,278936,69,68,76,75,74,88,94,89,93,92,238722] [1,149384491153654,2185712308843052,8844412784031070,20132306343403393,38293686972210581,22181705623060769,1] [140678,51,74424,52,145999,73569,0,2,3,35,37,31,16,40,35,187,99,129,93,124,39,60,16,3,238722,42,75,76786,27,58,36,78,261884,82557,154440,220195,74,73,82,80,79,98,103,99,93,92,238403] [1,194488542838302,2878152641596651,11435396370053512,26028400398541459,48845983462482202,28883952396257648,1] [145999,51,73569,52,148501,73899,0,3,5,33,37,29,20,40,33,197,99,130,94,125,40,60,16,3,238403,43,75,76786,27,58,34,82,261884,82557,154440,220195,78,77,88,85,83,107,112,108,93,92,241618] [1,122716469598086,1814605823343402,7218909432859567,16431041294965793,30865342743804841,18230420473402102,1] [148501,51,73899,53,149738,74019,0,5,6,30,36,30,24,40,36,206,99,130,94,125,39,59,16,3,241618,42,75,76786,27,58,35,87,261884,82557,154440,226801,83,82,94,89,88,116,121,117,93,92,243204] [1,155921931381736,2306017595366319,9171936488952186,20875986971843966,39213907549486536,23172321197760352,1] [149738,51,74019,52,150301,74062,0,6,7,27,37,29,23,40,36,215,99,129,94,125,39,60,16,3,243204,42,74,76786,27,58,36,92,261884,82557,154440,226801,88,86,100,94,93,126,130,127,94,92,243677] [1,197882342386176,2926646590405822,11640190312086280,26493825776510377,49766218316906919,29409075674424652,1] [150301,51,74062,53,150557,74075,0,8,9,25,37,29,24,40,37,225,99,130,95,126,40,60,16,3,243677,43,75,76786,27,59,35,96,261884,82557,154440,226801,92,91,106,98,97,135,139,136,93,92,243821] [1,125540631523477,1856720737705316,7384772021913068,16808192845585319,31572552312185046,18657327461248744,1] [150557,51,74075,52,150673,74081,0,9,10,22,38,30,22,40,36,234,99,130,95,125,39,59,16,3,243821,42,75,76786,27,58,35,101,261884,82557,154440,226801,97,96,112,103,102,144,149,145,93,92,243899] [1,159293498594714,2355919194777822,9370248121663435,21327250235123661,40061095281548058,23673448828158534,1] [150673,51,74081,52,150726,74084,0,10,11,19,37,29,23,40,36,243,99,129,94,125,40,60,16,3,243899,42,74,76786,27,58,36,106,261884,82557,154440,226801,102,100,118,108,107,154,158,154,94,92,243927] [1,202123365251353,2989362041178104,11889646092081629,27061569392273153,50832372933279789,30038519230725417,1] [150726,52,74084,53,150750,74085,0,11,12,16,36,30,24,40,36,252,98,129,94,125,40,60,16,3,243927,43,75,76786,27,58,35,110,261884,82557,154440,226801,106,105,123,112,111,163,167,164,93,92,243938] [1,128234658983811,1896562514575461,7543242031978956,17168875841470502,32249959397436989,19057495644771813,1] [150750,51,74085,52,150761,74086,0,12,13,16,38,30,22,40,36,262,99,130,95,125,39,59,16,3,243938,42,75,76786,27,58,35,115,262144,82688,154440,226801,111,110,129,117,116,172,177,173,0,0,243942] [1,162714049221915,2406505669126078,9571443682782770,21785204887552681,40921242336355896,24181599856999413,1]

open RowEval
theorem binRows_eq : (P512.binL 7).map CwCut.dtFast = P512.tk 8 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 7 65536).map CwCut.dtFast = P512.tk 8 weightForms := by rfl

private theorem depthChecks_11 : (bD0 7 KT S12 S11 P11 &&
    (bM 7 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 7 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 7 KT S12 S11 P11 &&
    (bM1D 7 KT S12 S11 P11))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_11 : bD0 7 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 7 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 7 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 7 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 7 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 7 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 7 KT S11 S10 P10 &&
    (bM 7 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 7 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 7 KT S11 S10 P10 &&
    (bM1D 7 KT S11 S10 P10))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_10 : bD0 7 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 7 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 7 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 7 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 7 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 7 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 7 KT S10 S9 P9 &&
    (bM 7 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 7 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 7 KT S10 S9 P9 &&
    (bM1D 7 KT S10 S9 P9))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_9 : bD0 7 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 7 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 7 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 7 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 7 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 7 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 7 KT S9 S8 P8 &&
    (bM 7 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 7 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 7 KT S9 S8 P8 &&
    (bM1D 7 KT S9 S8 P8))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_8 : bD0 7 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 7 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 7 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 7 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 7 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 7 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 7 KT S8 S7 P7 &&
    (bM 7 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 7 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 7 KT S8 S7 P7 &&
    (bM1D 7 KT S8 S7 P7))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_7 : bD0 7 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 7 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 7 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 7 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 7 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 7 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 7 KT S7 S6 P6 &&
    (bM 7 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 7 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 7 KT S7 S6 P6 &&
    (bM1D 7 KT S7 S6 P6))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_6 : bD0 7 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 7 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 7 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 7 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 7 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 7 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 7 KT S6 S5 P5 &&
    (bM 7 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 7 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 7 KT S6 S5 P5 &&
    (bM1D 7 KT S6 S5 P5))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_5 : bD0 7 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 7 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 7 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 7 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 7 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 7 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 7 KT S5 S4 P4 &&
    (bM 7 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 7 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 7 KT S5 S4 P4 &&
    (bM1D 7 KT S5 S4 P4))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_4 : bD0 7 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 7 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 7 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 7 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 7 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 7 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 7 KT S4 S3 P3 &&
    (bM 7 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 7 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 7 KT S4 S3 P3 &&
    (bM1D 7 KT S4 S3 P3))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_3 : bD0 7 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 7 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 7 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 7 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 7 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 7 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 7 KT S3 S2 P2 &&
    (bM 7 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 7 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 7 KT S3 S2 P2 &&
    (bM1D 7 KT S3 S2 P2))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_2 : bD0 7 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 7 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 7 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 7 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 7 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 7 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 7 KT S2 S1 P1 &&
    (bM 7 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 7 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 7 KT S2 S1 P1 &&
    (bM1D 7 KT S2 S1 P1))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_1 : bD0 7 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 7 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 7 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 7 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 7 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 7 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 7 KT S1 S0 P0 &&
    (bM 7 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 7 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 7 KT S1 S0 P0 &&
    (bM1D 7 KT S1 S0 P0))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_0 : bD0 7 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 7 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 7 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 7 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 7 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 7 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R7
