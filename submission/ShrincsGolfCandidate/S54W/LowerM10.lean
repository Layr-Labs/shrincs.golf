-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 10, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R10
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 10 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,63,63,64,46,55,94,91,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842] [0,49853810000866,106853535090436083,528268394754525131,1113068766973709519,1741882558125604996,2350324251073376408,2910036072879492977,3412199827192661323,3857519452203901191,4250776465475666708] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734,21262452716980095,22741198694442361,23979143289107214] [65536,53,65536,52,65538,65539,1,0,1,10,10,22,22,0,0,130,67,102,67,101,42,57,16,3,70110,42,74,65536,26,59,33,64,261884,65536,184410,184410,60,58,64,65,64,68,69,68,94,92,196608] [3770452847,28372144399504,552826401352536,2667574199736693,6353171536702682,11477923892241864,17929848798630626,25599815483960683,39403944969126521,12867332642601709,3] [65538,52,65539,52,132873,82026,1,0,2,38,36,32,0,40,14,166,98,129,97,127,41,60,16,3,196608,44,75,79889,27,58,35,66,242485,89162,163846,213781,63,61,69,70,68,77,79,77,93,91,196608] [21011968792,51806094250429,912394771643622,3522934335421551,8129431267367273,15188904776313559,25281479185769960,38818079401769117,64523519276394760,40932655722531926,2] [132873,52,82026,53,133145,74775,0,0,1,39,37,28,27,37,40,177,100,131,98,126,39,59,16,3,196608,42,75,78322,27,58,34,72,242485,82557,159074,207555,67,67,74,74,73,86,91,87,92,92,196608] [15990069986,35594043879535,568533631861883,2220066819478526,5134480678266722,9544593018485604,15852913519238879,24317698712415186,40416267745462638,22292271020022407,2] [133145,51,74775,52,134932,74260,0,1,3,37,37,29,22,40,37,185,99,130,94,125,40,60,16,3,196608,43,75,75281,27,59,35,76,261884,82557,159074,207555,72,71,80,79,77,95,100,96,93,92,196608] [22615871617,49112971050623,796669882124001,3078458968689403,7039457795886642,12992248053545341,21370598250367151,32451460353795125,53398574104620242,29921159362824565,1] [134932,52,74260,53,135458,74614,0,2,3,33,35,29,23,40,34,193,98,129,93,125,39,59,16,3,196608,42,74,75281,27,59,34,81,261884,82557,163846,207555,76,75,85,83,82,104,108,105,93,92,196608] [12097035029,30434151811197,530337852800325,2073080526149576,4792483319794912,8921550327560354,14751407497694393,22483476137778480,37088974903042589,22298917575823005,1] [135458,51,74614,53,135772,74910,0,4,5,33,37,29,24,40,37,203,99,130,95,126,40,60,16,3,196608,43,75,76786,27,59,35,85,261884,82557,163846,207555,81,80,91,87,86,113,117,114,93,92,196608] [16573954310,41665420879114,726222474401621,2838116929892935,6560528373502915,12212483004748480,20192691311139906,30777559725551369,50773339728667651,30545749099598268,1] [135772,51,74910,52,135889,74902,0,5,6,30,38,28,23,40,37,212,99,129,95,126,39,59,16,3,196608,42,74,76786,27,59,34,90,261884,82557,163846,207555,85,84,97,92,91,123,126,123,93,92,196608] [11332015633,28485576489647,496512816802811,1940354105439442,4485188477438782,8348984116728694,13804159405787401,21039528796866231,34707668688753000,20880359771371757,1] [135889,51,74902,53,135938,74901,0,7,7,27,37,29,24,40,37,221,98,129,95,126,40,59,16,3,196608,43,75,76786,27,59,35,94,261884,82557,163846,207555,90,89,103,96,96,132,135,132,93,92,196608] [15489912992,38939119127971,678718499635306,2652433789767752,6131091922326557,11412433159840049,18868461160863879,28756909145969388,47436279299178032,28534616739115893,1] [135938,52,74901,52,135957,74903,0,7,8,24,38,28,23,40,37,230,98,129,95,126,41,60,16,3,196608,43,74,76786,27,59,34,99,261884,82557,163846,207555,94,93,108,101,100,141,144,141,92,91,196608] [10588365022,26618170248048,463958220725253,1813163053760171,4191124250772446,7801337982649786,12898065379518311,19657403074286791,32425726525068166,19504534000052268,1] [135957,51,74903,52,135965,74903,0,8,9,23,37,29,24,40,37,239,98,129,95,126,40,59,16,3,196608,43,75,76786,27,58,34,103,261884,82557,163846,207555,99,98,114,106,105,150,153,150,93,92,196608] [14476792013,36393485228902,634343009470064,2479034427720959,5730269768450648,10666275564769560,17634643850793289,26876088346445852,44333051399418935,26666701741019113,1] [135965,51,74903,53,135968,74903,0,10,11,20,36,28,22,40,36,248,98,129,95,125,40,60,16,3,196608,43,74,76786,27,58,33,108,261884,82557,163846,207555,103,102,120,110,109,159,163,160,92,91,196608] [9896730336,24879616127798,433654916076155,1694739592304010,3917378847549091,7291754208673489,12055500762399291,18373167030346464,30307143759753156,18229891386389435,1] [135968,52,74903,52,135969,74903,0,10,11,17,37,29,23,40,36,257,98,129,94,125,39,59,16,3,196608,43,75,76786,27,59,34,112,262144,82688,163846,207555,108,107,125,115,114,168,172,169,0,0,196608] [13531454682,34017028199635,592920958776766,2317157142703226,5356093294966395,9969760145874627,16483056652371399,25120986081717778,41437763709909275,24925025281677585,1]

open RowEval
theorem binRows_eq : (P512.binL 10).map CwCut.dtFast = P512.tk 11 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 10 65536).map CwCut.dtFast = P512.tk 11 weightForms := by rfl

theorem d0_11 : bD0 10 KT S12 S11 P11 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_11 : (bM 10 KT MM.TS MM.K2g S12 S11 P11 && bM2 10 M2.SQ M2.TJ S12 S11 P11) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_11 : bM 10 KT MM.TS MM.K2g S12 S11 P11 = true := (Bool.and_eq_true_iff.mp middlePair_11).1
theorem m2_11 : bM2 10 M2.SQ M2.TJ S12 S11 P11 = true := (Bool.and_eq_true_iff.mp middlePair_11).2
theorem m1S_11 : bM1S 10 KT S12 S11 P11 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_11 : bM1D 10 KT S12 S11 P11 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk11 : ChkL 10 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 10 KT S11 S10 P10 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_10 : (bM 10 KT MM.TS MM.K2g S11 S10 P10 && bM2 10 M2.SQ M2.TJ S11 S10 P10) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_10 : bM 10 KT MM.TS MM.K2g S11 S10 P10 = true := (Bool.and_eq_true_iff.mp middlePair_10).1
theorem m2_10 : bM2 10 M2.SQ M2.TJ S11 S10 P10 = true := (Bool.and_eq_true_iff.mp middlePair_10).2
theorem m1S_10 : bM1S 10 KT S11 S10 P10 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_10 : bM1D 10 KT S11 S10 P10 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk10 : ChkL 10 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 10 KT S10 S9 P9 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_9 : (bM 10 KT MM.TS MM.K2g S10 S9 P9 && bM2 10 M2.SQ M2.TJ S10 S9 P9) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_9 : bM 10 KT MM.TS MM.K2g S10 S9 P9 = true := (Bool.and_eq_true_iff.mp middlePair_9).1
theorem m2_9 : bM2 10 M2.SQ M2.TJ S10 S9 P9 = true := (Bool.and_eq_true_iff.mp middlePair_9).2
theorem m1S_9 : bM1S 10 KT S10 S9 P9 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_9 : bM1D 10 KT S10 S9 P9 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk9 : ChkL 10 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 10 KT S9 S8 P8 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_8 : (bM 10 KT MM.TS MM.K2g S9 S8 P8 && bM2 10 M2.SQ M2.TJ S9 S8 P8) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_8 : bM 10 KT MM.TS MM.K2g S9 S8 P8 = true := (Bool.and_eq_true_iff.mp middlePair_8).1
theorem m2_8 : bM2 10 M2.SQ M2.TJ S9 S8 P8 = true := (Bool.and_eq_true_iff.mp middlePair_8).2
theorem m1S_8 : bM1S 10 KT S9 S8 P8 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_8 : bM1D 10 KT S9 S8 P8 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk8 : ChkL 10 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 10 KT S8 S7 P7 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_7 : (bM 10 KT MM.TS MM.K2g S8 S7 P7 && bM2 10 M2.SQ M2.TJ S8 S7 P7) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_7 : bM 10 KT MM.TS MM.K2g S8 S7 P7 = true := (Bool.and_eq_true_iff.mp middlePair_7).1
theorem m2_7 : bM2 10 M2.SQ M2.TJ S8 S7 P7 = true := (Bool.and_eq_true_iff.mp middlePair_7).2
theorem m1S_7 : bM1S 10 KT S8 S7 P7 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_7 : bM1D 10 KT S8 S7 P7 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk7 : ChkL 10 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 10 KT S7 S6 P6 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_6 : (bM 10 KT MM.TS MM.K2g S7 S6 P6 && bM2 10 M2.SQ M2.TJ S7 S6 P6) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_6 : bM 10 KT MM.TS MM.K2g S7 S6 P6 = true := (Bool.and_eq_true_iff.mp middlePair_6).1
theorem m2_6 : bM2 10 M2.SQ M2.TJ S7 S6 P6 = true := (Bool.and_eq_true_iff.mp middlePair_6).2
theorem m1S_6 : bM1S 10 KT S7 S6 P6 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_6 : bM1D 10 KT S7 S6 P6 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk6 : ChkL 10 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 10 KT S6 S5 P5 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_5 : (bM 10 KT MM.TS MM.K2g S6 S5 P5 && bM2 10 M2.SQ M2.TJ S6 S5 P5) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_5 : bM 10 KT MM.TS MM.K2g S6 S5 P5 = true := (Bool.and_eq_true_iff.mp middlePair_5).1
theorem m2_5 : bM2 10 M2.SQ M2.TJ S6 S5 P5 = true := (Bool.and_eq_true_iff.mp middlePair_5).2
theorem m1S_5 : bM1S 10 KT S6 S5 P5 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_5 : bM1D 10 KT S6 S5 P5 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk5 : ChkL 10 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 10 KT S5 S4 P4 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_4 : (bM 10 KT MM.TS MM.K2g S5 S4 P4 && bM2 10 M2.SQ M2.TJ S5 S4 P4) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_4 : bM 10 KT MM.TS MM.K2g S5 S4 P4 = true := (Bool.and_eq_true_iff.mp middlePair_4).1
theorem m2_4 : bM2 10 M2.SQ M2.TJ S5 S4 P4 = true := (Bool.and_eq_true_iff.mp middlePair_4).2
theorem m1S_4 : bM1S 10 KT S5 S4 P4 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_4 : bM1D 10 KT S5 S4 P4 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk4 : ChkL 10 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 10 KT S4 S3 P3 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_3 : (bM 10 KT MM.TS MM.K2g S4 S3 P3 && bM2 10 M2.SQ M2.TJ S4 S3 P3) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_3 : bM 10 KT MM.TS MM.K2g S4 S3 P3 = true := (Bool.and_eq_true_iff.mp middlePair_3).1
theorem m2_3 : bM2 10 M2.SQ M2.TJ S4 S3 P3 = true := (Bool.and_eq_true_iff.mp middlePair_3).2
theorem m1S_3 : bM1S 10 KT S4 S3 P3 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_3 : bM1D 10 KT S4 S3 P3 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk3 : ChkL 10 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 10 KT S3 S2 P2 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_2 : (bM 10 KT MM.TS MM.K2g S3 S2 P2 && bM2 10 M2.SQ M2.TJ S3 S2 P2) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_2 : bM 10 KT MM.TS MM.K2g S3 S2 P2 = true := (Bool.and_eq_true_iff.mp middlePair_2).1
theorem m2_2 : bM2 10 M2.SQ M2.TJ S3 S2 P2 = true := (Bool.and_eq_true_iff.mp middlePair_2).2
theorem m1S_2 : bM1S 10 KT S3 S2 P2 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_2 : bM1D 10 KT S3 S2 P2 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk2 : ChkL 10 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 10 KT S2 S1 P1 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_1 : (bM 10 KT MM.TS MM.K2g S2 S1 P1 && bM2 10 M2.SQ M2.TJ S2 S1 P1) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_1 : bM 10 KT MM.TS MM.K2g S2 S1 P1 = true := (Bool.and_eq_true_iff.mp middlePair_1).1
theorem m2_1 : bM2 10 M2.SQ M2.TJ S2 S1 P1 = true := (Bool.and_eq_true_iff.mp middlePair_1).2
theorem m1S_1 : bM1S 10 KT S2 S1 P1 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_1 : bM1D 10 KT S2 S1 P1 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk1 : ChkL 10 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 10 KT S1 S0 P0 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_0 : (bM 10 KT MM.TS MM.K2g S1 S0 P0 && bM2 10 M2.SQ M2.TJ S1 S0 P0) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_0 : bM 10 KT MM.TS MM.K2g S1 S0 P0 = true := (Bool.and_eq_true_iff.mp middlePair_0).1
theorem m2_0 : bM2 10 M2.SQ M2.TJ S1 S0 P0 = true := (Bool.and_eq_true_iff.mp middlePair_0).2
theorem m1S_0 : bM1S 10 KT S1 S0 P0 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_0 : bM1D 10 KT S1 S0 P0 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk0 : ChkL 10 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R10
