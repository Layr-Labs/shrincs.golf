-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 9, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R9
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 9 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,63,63,64,46,55,94,91,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533] [0,49853810000866,106853535090436083,528268394754525131,1113068766973709519,1741882558125604996,2350324251073376408,2910036072879492977,3412199827192661323,3857519452203901191] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734,21262452716980095,22741198694442361] [65536,53,65536,52,65538,65539,1,0,1,10,10,22,22,0,0,130,67,102,67,101,41,57,16,3,70110,42,75,65536,26,58,34,64,261884,65536,184410,184410,61,59,64,65,64,68,69,69,95,93,604219] [902364440,60025856939415,1169593599012578,5643684348775414,13441161175690453,24283394649478052,37933464372504882,54081152686917270,21802697098290828,3] [65538,52,65539,52,132873,82026,1,0,2,39,37,31,0,40,15,167,99,130,98,127,40,60,16,3,604219,48,75,88203,27,59,35,62,242485,89162,163846,343056,63,57,69,70,68,77,80,78,93,87,393122] [5094724941,51558839569018,893256252189591,3505136108757274,8205453124846227,15498615688740774,25798264554192125,39612317671841852,29632414185993121,2] [132873,52,82026,53,135383,77170,0,0,1,40,38,29,28,37,40,178,101,131,98,126,38,59,16,3,393122,43,74,83116,27,58,35,71,242485,82557,163846,278936,68,65,74,74,73,87,92,88,93,90,244566] [6784698846,64934608471708,1119984317671601,4426851437099259,10291748838026173,19361331004905343,32160066683682679,49334038750449141,35317923853019887,2] [135383,51,77170,52,138060,74784,0,1,2,37,37,29,13,40,36,185,98,129,93,124,39,59,16,3,244566,43,75,76786,27,59,34,76,261884,82557,159074,220195,72,71,80,79,78,96,101,97,93,92,237482] [5457629572,47795145998070,765831211075343,2989421355017198,6904456269728934,12871147629499995,21171207518609629,32147465623291128,21443640374452606,1] [138060,51,74784,53,139055,74630,0,3,4,34,36,30,17,40,33,194,98,129,93,125,40,60,16,3,237482,43,74,76786,27,59,35,81,261884,82557,163846,220195,77,75,86,83,82,105,109,106,93,91,241715] [5387573324,57813063890551,992206467983098,3931484599980167,9199453688398152,17281799944393519,28571460808590391,43542684967934695,31056308707598351,1] [139055,51,74630,52,139566,74935,0,4,5,32,38,28,22,40,36,204,99,130,95,126,39,59,16,3,241715,43,75,76786,27,59,36,85,261884,82557,163846,226801,82,80,92,88,87,114,118,115,94,92,241808] [7206550502,77265837228378,1326420629924529,5254519019312137,12294161465152466,23094469675403502,38181337594476926,58189696603848802,41530646339225043,1] [139566,51,74935,53,139772,74930,0,6,7,29,37,29,22,40,37,213,99,130,95,126,40,60,16,3,241808,43,74,76786,27,59,35,90,261884,82557,163846,226801,86,84,98,92,91,123,127,124,93,91,241604] [4810963794,51576850491922,885440637453638,3507526881505498,8206621211496284,15416065025819609,25487082691885221,38843715449128882,27725329205784813,1] [139772,52,74930,52,139859,74927,0,6,7,26,38,30,22,40,36,222,99,129,95,126,39,59,16,3,241604,43,75,76786,27,58,35,94,261884,82557,163846,226801,91,89,103,97,96,133,136,133,93,91,241579] [6419434612,68830626774278,1181648997995685,4680926667641409,10951840829644985,20572199619066542,34010182928488433,51831024036112221,36992266306045311,1] [139859,51,74927,52,139895,74928,0,7,8,25,37,29,21,40,36,231,98,129,95,125,40,59,16,3,241579,43,74,76786,27,58,34,99,261884,82557,163846,226801,95,93,109,102,101,142,146,142,93,91,241608] [4283798929,45933657869643,788558130503667,3123780455030038,7308652754690208,13728754576822037,22696486261226932,34588974196835401,24685783765535228,1] [139895,51,74928,53,139910,74929,0,9,10,22,36,30,22,40,36,240,98,129,94,125,40,60,16,3,241608,44,75,76786,27,58,35,103,261884,82557,163846,226801,100,98,115,106,105,151,155,152,93,91,241613] [5717712025,61309557678983,1052521034425725,4169443196878068,9755162163634400,18324307377217540,30293823612154412,46167036643640317,32948760643084244,1] [139910,51,74929,52,139917,74929,0,10,11,19,37,29,21,40,36,249,98,129,94,125,39,59,16,3,241613,43,75,76786,27,59,34,108,261884,82557,163846,226801,104,103,121,111,110,160,164,161,93,92,241614] [3815850177,40916573036848,702427902612155,2782589147032407,6510357680249116,12229189542579469,20217338371642922,30810687696665194,21989076479980921,1] [139917,51,74929,53,139919,74929,0,12,13,17,37,29,22,40,37,259,99,130,95,126,40,60,16,3,241614,43,74,76786,27,59,35,113,262144,82688,163846,226801,109,107,127,115,114,169,173,170,0,0,241614] [5093217792,54613670566440,937570685166595,3714079320715985,8689745787581427,16322989409266492,26985182034864973,41124651111498404,29350020054509654,1]

open RowEval
theorem binRows_eq : (P512.binL 9).map CwCut.dtFast = P512.tk 10 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 9 65536).map CwCut.dtFast = P512.tk 10 weightForms := by rfl

private theorem depthChecks_11 : (bD0 9 KT S12 S11 P11 &&
    (bM 9 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 9 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 9 KT S12 S11 P11 &&
    (bM1D 9 KT S12 S11 P11))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_11 : bD0 9 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 9 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 9 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 9 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 9 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 9 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 9 KT S11 S10 P10 &&
    (bM 9 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 9 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 9 KT S11 S10 P10 &&
    (bM1D 9 KT S11 S10 P10))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_10 : bD0 9 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 9 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 9 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 9 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 9 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 9 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 9 KT S10 S9 P9 &&
    (bM 9 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 9 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 9 KT S10 S9 P9 &&
    (bM1D 9 KT S10 S9 P9))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_9 : bD0 9 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 9 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 9 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 9 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 9 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 9 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 9 KT S9 S8 P8 &&
    (bM 9 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 9 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 9 KT S9 S8 P8 &&
    (bM1D 9 KT S9 S8 P8))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_8 : bD0 9 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 9 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 9 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 9 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 9 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 9 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 9 KT S8 S7 P7 &&
    (bM 9 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 9 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 9 KT S8 S7 P7 &&
    (bM1D 9 KT S8 S7 P7))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_7 : bD0 9 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 9 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 9 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 9 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 9 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 9 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 9 KT S7 S6 P6 &&
    (bM 9 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 9 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 9 KT S7 S6 P6 &&
    (bM1D 9 KT S7 S6 P6))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_6 : bD0 9 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 9 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 9 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 9 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 9 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 9 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 9 KT S6 S5 P5 &&
    (bM 9 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 9 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 9 KT S6 S5 P5 &&
    (bM1D 9 KT S6 S5 P5))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_5 : bD0 9 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 9 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 9 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 9 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 9 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 9 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 9 KT S5 S4 P4 &&
    (bM 9 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 9 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 9 KT S5 S4 P4 &&
    (bM1D 9 KT S5 S4 P4))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_4 : bD0 9 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 9 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 9 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 9 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 9 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 9 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 9 KT S4 S3 P3 &&
    (bM 9 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 9 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 9 KT S4 S3 P3 &&
    (bM1D 9 KT S4 S3 P3))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_3 : bD0 9 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 9 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 9 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 9 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 9 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 9 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 9 KT S3 S2 P2 &&
    (bM 9 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 9 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 9 KT S3 S2 P2 &&
    (bM1D 9 KT S3 S2 P2))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_2 : bD0 9 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 9 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 9 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 9 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 9 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 9 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 9 KT S2 S1 P1 &&
    (bM 9 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 9 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 9 KT S2 S1 P1 &&
    (bM1D 9 KT S2 S1 P1))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_1 : bD0 9 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 9 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 9 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 9 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 9 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 9 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 9 KT S1 S0 P0 &&
    (bM 9 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 9 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 9 KT S1 S0 P0 &&
    (bM1D 9 KT S1 S0 P0))))) = true := by
  rw [CwCut.bD0_cut, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_0 : bD0 9 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 9 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 9 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 9 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 9 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 9 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R9
