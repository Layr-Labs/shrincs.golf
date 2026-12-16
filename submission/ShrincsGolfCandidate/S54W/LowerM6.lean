-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 6, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R6
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 6 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,61,61,61,63,63,66,46,56,93,90,53] [0,5195017314106977,200527929066213408,485934984173608218,734367367159741587,939901422504914470,1108469251128053215] [0,49853810000866,106853535090436083,528268394754525131,1113068766973709519,1741882558125604996,2350324251073376408] [0,5195017314106977,200527929066213408,485934984173608218,734367367159741587,939901422504914470,1108469251128053215] [0,5195017314106977,200527929066213408,485934984173608218,734367367159741587,939901422504914470,1108469251128053215] [0,162344291065844,6266497783319169,15185468255425257,22948980223741925,29371919453278578,34639664097751663] [65536,52,65536,51,65538,65539,1,0,2,10,10,22,22,0,0,132,69,101,69,99,40,59,16,3,65537,41,74,65536,26,57,35,66,261884,65536,159074,184410,63,60,66,67,65,71,73,72,95,92,604219] [3,302770955521064,5088920021121975,21182058193710171,43453033467071087,17710551503395480,3] [65538,52,65539,52,132873,80583,1,0,2,38,36,30,0,40,16,170,99,130,97,126,39,59,16,3,604219,44,75,88203,27,58,37,67,261884,82557,93439,343056,66,62,71,72,70,80,84,81,95,91,379008] [2,1309308216093486,12042388970745956,28012562337145116,38869455288990565,16308790650473034,2] [132873,51,80583,54,143845,66897,0,2,3,40,38,30,26,38,40,182,102,133,98,127,40,60,16,3,379008,42,75,81486,27,58,38,74,261884,82557,93439,270812,71,69,77,75,74,89,95,90,95,93,217054] [1,1713641727417719,15805434123451627,36863887508582809,50851973820423494,20922621397330901,1] [143845,51,66897,52,151166,68543,0,3,4,33,37,33,19,40,34,187,98,128,92,124,38,59,16,3,217054,42,75,75281,27,57,36,78,261884,82557,93439,213781,75,73,83,80,79,99,103,100,95,93,230303] [1,1014047837275759,9361518052130842,21853347444622670,30086552916392680,12305111169118007,1] [151166,51,68543,53,154934,70267,0,5,5,30,36,34,21,40,31,196,97,128,93,124,39,59,16,3,230303,43,75,75281,27,58,37,82,261884,82557,93439,220195,80,77,89,84,84,108,112,109,95,92,242013] [1,1257191233775866,11608368982666150,27094708009074692,37334041858116610,15312915857316927,1] [154934,51,70267,52,156865,70906,0,6,7,27,37,33,25,40,36,205,97,128,93,124,40,60,16,3,242013,43,75,76786,27,58,38,87,261884,82557,93439,226801,85,82,95,89,88,117,121,118,96,93,243396] [1,1564541542798439,14446503257650740,33716212819876653,46473663076246265,19083116405507548,1] [156865,51,70906,53,157797,70942,0,8,8,25,37,33,24,40,37,215,98,128,94,125,38,59,16,3,243396,42,74,76786,27,57,36,92,261884,82557,93439,226801,89,86,101,93,93,127,130,128,95,92,243696] [1,968232810838217,8940443896856570,20866112557853747,28759941711080431,11807646074523277,1] [157797,51,70942,52,158244,71026,0,9,9,22,38,34,24,40,36,224,97,128,94,125,39,59,16,3,243696,43,75,76786,27,58,37,96,261884,82557,93439,226801,94,91,107,98,98,136,139,137,95,92,244778] [1,1197948546389876,11061625635826013,25816771277818795,35583531212288148,14609149820907370,1] [158244,51,71026,52,158457,71092,0,10,11,19,37,33,23,40,36,233,97,128,94,125,40,60,16,3,244778,43,75,76786,27,58,38,101,261884,82557,93439,226801,99,96,113,103,102,145,148,146,96,93,245090] [1,1482522531865945,13689336844597396,31949502250796093,44036763580592149,18080382251015203,1] [158457,51,71092,53,158559,71109,0,12,12,17,37,33,24,40,37,243,98,128,95,125,38,59,16,3,245090,42,74,76786,27,57,36,106,261884,82557,93439,226801,103,100,119,107,107,155,158,156,95,92,245196] [1,917288219679380,8470070013539804,19768279262276560,27247134657674011,11187071125312350,1] [158559,51,71109,52,158607,71122,0,13,13,14,38,34,24,40,36,252,97,128,94,125,39,59,16,3,245196,43,75,76786,27,58,37,110,261884,82557,93439,226801,108,105,125,112,112,164,167,165,95,92,245342] [1,1135069692897470,10481030870650419,24461654774341011,33716138430989706,13843099568928371,1] [158607,51,71122,52,158630,71133,0,14,14,12,38,32,23,40,37,262,98,128,95,126,39,60,16,3,245342,43,75,76786,27,57,37,115,262144,82688,93439,226801,113,110,131,117,117,174,176,175,0,0,245411] [1,1404555609647385,12969417665025359,30269297507145621,41720977493122136,17129713695661473,1]

open RowEval
theorem binRows_eq : (P512.binL 6).map CwCut.dtFast = P512.tk 7 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 6 65536).map CwCut.dtFast = P512.tk 7 weightForms := by rfl

private theorem depthChecks_11 : (bD0 6 KT S12 S11 P11 &&
    (bM 6 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 6 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 6 KT S12 S11 P11 &&
    (bM1D 6 KT S12 S11 P11))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_11 : bD0 6 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 6 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 6 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 6 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 6 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 6 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 6 KT S11 S10 P10 &&
    (bM 6 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 6 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 6 KT S11 S10 P10 &&
    (bM1D 6 KT S11 S10 P10))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_10 : bD0 6 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 6 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 6 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 6 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 6 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 6 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 6 KT S10 S9 P9 &&
    (bM 6 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 6 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 6 KT S10 S9 P9 &&
    (bM1D 6 KT S10 S9 P9))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_9 : bD0 6 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 6 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 6 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 6 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 6 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 6 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 6 KT S9 S8 P8 &&
    (bM 6 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 6 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 6 KT S9 S8 P8 &&
    (bM1D 6 KT S9 S8 P8))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_8 : bD0 6 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 6 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 6 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 6 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 6 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 6 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 6 KT S8 S7 P7 &&
    (bM 6 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 6 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 6 KT S8 S7 P7 &&
    (bM1D 6 KT S8 S7 P7))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_7 : bD0 6 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 6 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 6 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 6 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 6 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 6 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 6 KT S7 S6 P6 &&
    (bM 6 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 6 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 6 KT S7 S6 P6 &&
    (bM1D 6 KT S7 S6 P6))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_6 : bD0 6 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 6 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 6 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 6 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 6 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 6 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 6 KT S6 S5 P5 &&
    (bM 6 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 6 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 6 KT S6 S5 P5 &&
    (bM1D 6 KT S6 S5 P5))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_5 : bD0 6 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 6 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 6 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 6 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 6 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 6 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 6 KT S5 S4 P4 &&
    (bM 6 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 6 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 6 KT S5 S4 P4 &&
    (bM1D 6 KT S5 S4 P4))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_4 : bD0 6 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 6 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 6 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 6 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 6 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 6 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 6 KT S4 S3 P3 &&
    (bM 6 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 6 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 6 KT S4 S3 P3 &&
    (bM1D 6 KT S4 S3 P3))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_3 : bD0 6 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 6 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 6 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 6 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 6 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 6 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 6 KT S3 S2 P2 &&
    (bM 6 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 6 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 6 KT S3 S2 P2 &&
    (bM1D 6 KT S3 S2 P2))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_2 : bD0 6 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 6 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 6 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 6 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 6 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 6 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 6 KT S2 S1 P1 &&
    (bM 6 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 6 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 6 KT S2 S1 P1 &&
    (bM1D 6 KT S2 S1 P1))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_1 : bD0 6 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 6 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 6 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 6 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 6 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 6 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 6 KT S1 S0 P0 &&
    (bM 6 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 6 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 6 KT S1 S0 P0 &&
    (bM1D 6 KT S1 S0 P0))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_0 : bD0 6 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 6 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 6 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 6 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 6 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 6 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R6
