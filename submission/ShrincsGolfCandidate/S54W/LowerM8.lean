-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 8, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R8
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 8 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,63,63,65,45,55,94,91,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009] [0,49853810000866,106853535090436083,528268394754525131,1113068766973709519,1741882558125604996,2350324251073376408,2910036072879492977,3412199827192661323] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734,21262452716980095] [65536,53,65536,52,65538,65539,1,0,1,10,10,22,22,0,0,130,67,101,67,100,40,57,16,3,65537,42,75,65536,26,59,36,64,261884,65536,184410,184410,62,59,64,65,64,69,70,70,95,92,604219] [3,112421268951082,2190509278206074,10569947492612772,25173691348918342,45479885397868710,70940803105585287,26489903947234922,3] [65538,51,65539,51,132873,82043,1,0,2,40,38,30,0,40,16,168,99,130,98,127,39,59,16,3,604219,46,74,88203,27,59,36,64,261884,89162,163846,343056,64,58,70,71,69,78,81,79,93,87,393668] [2,103064280113105,1785148162676555,7006851711465165,16405500816669296,30989273978275953,51585059673130501,34804271831384428,2] [132873,52,82043,53,137878,76322,0,0,2,39,37,30,27,37,40,179,101,132,98,127,40,60,16,3,393668,43,74,83116,27,58,34,72,242485,82557,163846,278936,68,66,75,75,73,87,92,88,93,91,240073] [2,63922740099578,1075266230019833,4328822827755473,10234100611768342,19466296537732609,32588192434578070,20466900441833476,2] [137878,51,76322,53,141701,74520,0,2,3,36,36,30,14,40,36,186,99,129,94,124,38,59,16,3,240073,42,75,76786,27,58,35,77,261884,82557,163846,220195,73,72,81,79,78,97,102,98,93,92,237306] [1,85332336625922,1493895698100843,5831990024374117,13471565567123990,25113644560850132,41307117807311794,27258639416297031,1] [141701,51,74520,52,143326,75066,0,3,4,33,37,29,18,40,33,195,98,129,93,125,39,59,16,3,237306,43,75,76786,27,59,36,81,261884,82557,163846,220195,78,76,87,84,83,106,110,107,94,92,240458] [1,109964755461044,1887126775626525,7478272544159962,17498319700240290,32869749387465702,54339424064490374,35085740506235186,1] [143326,51,75066,53,144125,74932,0,5,6,31,37,29,23,40,36,205,99,130,95,126,40,60,16,3,240458,43,75,76786,27,59,35,86,261884,82557,163846,220195,82,81,93,88,87,115,119,116,93,92,241963] [1,71669949424500,1230215877819271,4874119048047775,11404077937950898,21421220805777492,35412897261986717,22876900475092884,1] [144125,52,74932,52,144468,74945,0,5,6,28,38,30,22,40,36,214,99,130,95,126,39,59,16,3,241963,42,74,76786,27,58,35,91,261884,82557,163846,226801,87,85,98,93,92,124,128,125,93,91,241876] [1,93322018443391,1601914324109938,6346666083032899,14849216490145449,27892089515458671,46109695353912886,29787899363222212,1] [144468,51,74945,52,144618,74943,0,6,8,27,37,29,23,40,36,223,99,130,95,125,40,60,16,3,241876,43,75,76786,27,58,34,95,261884,82557,163846,226801,91,90,104,98,96,133,138,134,93,92,241878] [1,60746867998421,1042743477033404,4131289955072144,9665911354701060,18155905874706937,30014149370164993,19389423577765231,1] [144618,51,74943,53,144683,74945,0,8,9,24,36,30,22,40,36,232,99,129,94,125,38,59,16,3,241878,42,74,76786,27,58,35,100,261884,82557,163846,226801,96,94,110,102,101,143,147,144,93,91,241915] [1,79087073234582,1357559033237228,5378578928773867,12584164820235082,23637357345198875,39075656323900854,25243103479484521,1] [144683,51,74945,52,144711,74946,0,9,10,22,38,28,23,40,37,242,99,130,95,126,39,59,16,3,241915,43,75,76786,27,59,36,104,261884,82557,163846,226801,101,99,116,107,106,152,156,153,94,92,241925] [1,102966840142010,1767464798497328,7002601641703995,16383858633893689,30774454028657239,50874220408780139,32865005926034019,1] [144711,51,74946,53,144724,74946,0,11,12,19,37,29,22,40,37,251,99,130,95,126,40,60,16,3,241925,43,75,76786,27,58,34,109,261884,82557,163846,226801,105,104,122,111,110,161,165,162,93,92,241927] [1,67028303062106,1150566762005793,4558485570895317,10665399983693056,20033250749860198,33117547290590918,21394145974251100,1] [144724,51,74946,52,144729,74946,0,12,13,16,38,30,22,40,36,260,99,130,95,126,39,59,16,3,241927,42,74,76786,27,58,35,114,262144,82688,163846,226801,110,108,128,116,115,170,174,171,0,0,241929] [1,87266972767734,1497969990463282,5934879817888237,13885732205093867,26082123789102232,43117104667227107,27853857953505273,1]

open RowEval
theorem binRows_eq : (P512.binL 8).map CwCut.dtFast = P512.tk 9 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 8 65536).map CwCut.dtFast = P512.tk 9 weightForms := by rfl

private theorem depthChecks_11 : (bD0 8 KT S12 S11 P11 &&
    (bM 8 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 8 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 8 KT S12 S11 P11 &&
    (bM1D 8 KT S12 S11 P11))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_11 : bD0 8 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 8 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 8 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 8 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 8 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 8 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 8 KT S11 S10 P10 &&
    (bM 8 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 8 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 8 KT S11 S10 P10 &&
    (bM1D 8 KT S11 S10 P10))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_10 : bD0 8 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 8 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 8 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 8 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 8 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 8 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 8 KT S10 S9 P9 &&
    (bM 8 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 8 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 8 KT S10 S9 P9 &&
    (bM1D 8 KT S10 S9 P9))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_9 : bD0 8 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 8 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 8 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 8 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 8 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 8 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 8 KT S9 S8 P8 &&
    (bM 8 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 8 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 8 KT S9 S8 P8 &&
    (bM1D 8 KT S9 S8 P8))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_8 : bD0 8 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 8 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 8 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 8 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 8 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 8 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 8 KT S8 S7 P7 &&
    (bM 8 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 8 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 8 KT S8 S7 P7 &&
    (bM1D 8 KT S8 S7 P7))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_7 : bD0 8 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 8 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 8 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 8 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 8 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 8 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 8 KT S7 S6 P6 &&
    (bM 8 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 8 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 8 KT S7 S6 P6 &&
    (bM1D 8 KT S7 S6 P6))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_6 : bD0 8 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 8 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 8 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 8 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 8 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 8 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 8 KT S6 S5 P5 &&
    (bM 8 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 8 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 8 KT S6 S5 P5 &&
    (bM1D 8 KT S6 S5 P5))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_5 : bD0 8 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 8 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 8 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 8 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 8 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 8 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 8 KT S5 S4 P4 &&
    (bM 8 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 8 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 8 KT S5 S4 P4 &&
    (bM1D 8 KT S5 S4 P4))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_4 : bD0 8 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 8 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 8 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 8 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 8 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 8 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 8 KT S4 S3 P3 &&
    (bM 8 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 8 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 8 KT S4 S3 P3 &&
    (bM1D 8 KT S4 S3 P3))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_3 : bD0 8 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 8 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 8 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 8 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 8 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 8 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 8 KT S3 S2 P2 &&
    (bM 8 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 8 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 8 KT S3 S2 P2 &&
    (bM1D 8 KT S3 S2 P2))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_2 : bD0 8 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 8 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 8 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 8 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 8 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 8 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 8 KT S2 S1 P1 &&
    (bM 8 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 8 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 8 KT S2 S1 P1 &&
    (bM1D 8 KT S2 S1 P1))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_1 : bD0 8 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 8 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 8 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 8 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 8 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 8 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 8 KT S1 S0 P0 &&
    (bM 8 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 8 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 8 KT S1 S0 P0 &&
    (bM1D 8 KT S1 S0 P0))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_0 : bD0 8 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 8 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 8 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 8 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 8 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 8 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R8
