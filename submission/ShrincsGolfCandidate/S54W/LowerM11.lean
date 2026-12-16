-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 11, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R11
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 11 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,63,63,64,46,55,94,91,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199] [0,49853810000866,106853535090436083,528268394754525131,1113068766973709519,1741882558125604996,2350324251073376408,2910036072879492977,3412199827192661323,3857519452203901191,4250776465475666708,4598067915261038628] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734,21262452716980095,22741198694442361,23979143289107214,25025058251269350] [65536,53,65536,52,65538,65539,1,0,2,10,10,22,22,0,0,130,67,103,67,102,42,57,16,3,70110,43,75,65536,26,59,33,63,261884,65536,184410,184410,60,58,64,65,63,67,68,68,94,92,196608] [14261686412,28066874086968,546878261305641,2638872413992203,6284814537200126,11354427079152576,17736932448374953,25324374066364259,39037160668638072,48670576589787681,15466474241563821,3] [65538,52,65539,52,132873,82025,1,0,2,37,35,33,0,40,13,165,98,129,97,127,39,59,16,3,196608,43,74,79889,27,59,34,66,242485,89162,163846,213781,62,60,69,70,68,76,78,77,92,90,196608] [25905071524,25909225662128,456308261169566,1761886937033594,4065663187482822,7596208636736374,12643630676919469,19413467276177783,32269126419792285,43656605461637203,27557956630597556,2] [132873,53,82025,53,131125,74778,1,0,1,38,36,29,28,37,40,176,100,130,98,126,40,60,16,3,196608,42,74,78322,27,59,35,72,242485,82557,159074,207555,67,66,73,74,73,86,90,86,93,92,196608] [43119419124,35606795561310,568829445908247,2220779797638537,5135865699036603,9546169482405383,15855050911897864,24320551846931678,40420917397323230,54693855794814697,30026632820550153,2] [131125,51,74778,53,132209,74260,0,1,2,38,36,28,21,40,37,184,98,129,94,125,41,60,16,3,196608,43,74,75281,27,59,34,76,261884,82557,159074,207555,71,70,79,78,77,95,99,95,92,91,196608] [30682831727,25151437103608,408028609389792,1576483543751225,3604855811291427,6653425609304645,10944728392767469,16620734901287150,27350858452748808,36625513671939283,20389664132611684,1] [132209,51,74260,52,132377,74609,0,2,3,35,37,29,21,40,34,193,98,129,94,126,40,59,16,3,196608,43,74,75281,27,59,35,80,261884,82557,163846,207555,76,74,85,83,82,104,107,104,93,91,196608] [32227508350,31924094250079,556284741216766,2174482932470609,5027205008249916,9359407060233130,15476848160833291,23590916637526125,38917986885512847,52230783259259565,31194579264662599,1] [132377,52,74609,53,132554,74896,0,3,4,32,36,28,22,40,36,202,98,129,95,126,41,60,16,3,196608,44,75,76786,27,59,34,84,261884,82557,163846,207555,80,79,90,87,86,113,116,113,92,91,196608] [22580541880,22365484209636,389818220640686,1523407793995811,3521658919166439,6556128117060761,10841033313616291,16524728696999919,27261572237831807,36588510692869669,21865597362735071,1] [132554,51,74896,52,132612,74887,0,4,5,31,37,29,22,40,37,211,98,129,95,126,40,59,16,3,196608,43,74,76786,27,59,35,89,261884,82557,163846,207555,85,83,96,92,91,122,125,122,93,91,196608] [31602442567,31300190467532,545558230548402,2131998332501520,4928429248520274,9174765375008737,15170556971784425,23123203314775093,38145983494744977,51194872760441606,30593361834390654,1] [132612,51,74887,53,132636,74887,0,6,7,28,36,28,23,40,37,220,98,129,95,126,41,60,16,3,196608,44,75,76786,27,59,34,93,261884,82557,163846,207555,89,88,102,96,95,131,134,131,92,91,196608] [22109536925,21897575663619,381669960594935,1491551545539088,3447894525390052,6418422136276474,10612499087908618,16174996460888750,26682361087227219,35807849905595924,21395608127301758,1] [132636,52,74887,52,132645,74888,0,6,7,25,37,29,22,40,37,229,98,129,95,126,40,59,16,3,196608,43,74,76786,27,59,35,98,261884,82557,163846,207555,94,92,107,101,100,140,143,140,93,91,196608] [30940001945,30643395444110,534104156380473,2087273973289820,4824972129261073,8981889048773258,14850934905598795,22634826495527065,37338074866700120,50107382917895509,29938626259015008,1] [132645,51,74888,53,132648,74889,0,8,9,24,36,28,23,40,37,238,98,129,95,126,41,60,16,3,196608,44,75,76786,27,59,34,102,261884,82557,163846,207555,98,97,113,105,104,149,152,149,92,91,196608] [21649759379,21442170330993,373729650339457,1460533090031438,3376184716965659,6284893336708722,10391602628980874,15838110802395423,26126201103166506,35060971224922787,20948298880523053,1] [132648,51,74889,52,132650,74889,0,9,10,21,37,29,22,40,37,247,98,129,95,126,40,59,16,3,196608,43,74,76786,27,59,35,107,261884,82557,163846,207555,103,101,119,110,109,158,161,158,93,91,196608] [30298471326,30007914342702,523027501314658,2043989538623174,4724908472234663,8795580051755687,14542811684878576,22165069571521455,36562910242035313,49066697213393814,29316333374681886,1] [132650,52,74889,53,132650,74889,0,10,11,18,36,28,23,40,37,256,98,129,95,126,41,60,16,3,196608,44,75,76786,27,59,34,111,262144,82688,163846,207555,107,106,124,114,113,167,170,167,0,0,196608] [21201175111,20997861108660,365985304250827,1430269023597440,3306224658897480,6154650649688632,10176234499962734,15509833003335924,25584592933835867,34334026280412012,20513818618418273,1]

open RowEval
theorem binRows_eq : (P512.binL 11).map CwCut.dtFast = P512.tk 12 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 11 65536).map CwCut.dtFast = P512.tk 12 weightForms := by rfl

theorem d0_11 : bD0 11 KT S12 S11 P11 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_11 : (bM 11 KT MM.TS MM.K2g S12 S11 P11 && bM2 11 M2.SQ M2.TJ S12 S11 P11) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_11 : bM 11 KT MM.TS MM.K2g S12 S11 P11 = true := (Bool.and_eq_true_iff.mp middlePair_11).1
theorem m2_11 : bM2 11 M2.SQ M2.TJ S12 S11 P11 = true := (Bool.and_eq_true_iff.mp middlePair_11).2
theorem m1S_11 : bM1S 11 KT S12 S11 P11 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_11 : bM1D 11 KT S12 S11 P11 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk11 : ChkL 11 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 11 KT S11 S10 P10 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_10 : (bM 11 KT MM.TS MM.K2g S11 S10 P10 && bM2 11 M2.SQ M2.TJ S11 S10 P10) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_10 : bM 11 KT MM.TS MM.K2g S11 S10 P10 = true := (Bool.and_eq_true_iff.mp middlePair_10).1
theorem m2_10 : bM2 11 M2.SQ M2.TJ S11 S10 P10 = true := (Bool.and_eq_true_iff.mp middlePair_10).2
theorem m1S_10 : bM1S 11 KT S11 S10 P10 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_10 : bM1D 11 KT S11 S10 P10 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk10 : ChkL 11 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 11 KT S10 S9 P9 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_9 : (bM 11 KT MM.TS MM.K2g S10 S9 P9 && bM2 11 M2.SQ M2.TJ S10 S9 P9) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_9 : bM 11 KT MM.TS MM.K2g S10 S9 P9 = true := (Bool.and_eq_true_iff.mp middlePair_9).1
theorem m2_9 : bM2 11 M2.SQ M2.TJ S10 S9 P9 = true := (Bool.and_eq_true_iff.mp middlePair_9).2
theorem m1S_9 : bM1S 11 KT S10 S9 P9 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_9 : bM1D 11 KT S10 S9 P9 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk9 : ChkL 11 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 11 KT S9 S8 P8 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_8 : (bM 11 KT MM.TS MM.K2g S9 S8 P8 && bM2 11 M2.SQ M2.TJ S9 S8 P8) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_8 : bM 11 KT MM.TS MM.K2g S9 S8 P8 = true := (Bool.and_eq_true_iff.mp middlePair_8).1
theorem m2_8 : bM2 11 M2.SQ M2.TJ S9 S8 P8 = true := (Bool.and_eq_true_iff.mp middlePair_8).2
theorem m1S_8 : bM1S 11 KT S9 S8 P8 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_8 : bM1D 11 KT S9 S8 P8 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk8 : ChkL 11 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 11 KT S8 S7 P7 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_7 : (bM 11 KT MM.TS MM.K2g S8 S7 P7 && bM2 11 M2.SQ M2.TJ S8 S7 P7) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_7 : bM 11 KT MM.TS MM.K2g S8 S7 P7 = true := (Bool.and_eq_true_iff.mp middlePair_7).1
theorem m2_7 : bM2 11 M2.SQ M2.TJ S8 S7 P7 = true := (Bool.and_eq_true_iff.mp middlePair_7).2
theorem m1S_7 : bM1S 11 KT S8 S7 P7 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_7 : bM1D 11 KT S8 S7 P7 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk7 : ChkL 11 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 11 KT S7 S6 P6 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_6 : (bM 11 KT MM.TS MM.K2g S7 S6 P6 && bM2 11 M2.SQ M2.TJ S7 S6 P6) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_6 : bM 11 KT MM.TS MM.K2g S7 S6 P6 = true := (Bool.and_eq_true_iff.mp middlePair_6).1
theorem m2_6 : bM2 11 M2.SQ M2.TJ S7 S6 P6 = true := (Bool.and_eq_true_iff.mp middlePair_6).2
theorem m1S_6 : bM1S 11 KT S7 S6 P6 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_6 : bM1D 11 KT S7 S6 P6 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk6 : ChkL 11 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 11 KT S6 S5 P5 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_5 : (bM 11 KT MM.TS MM.K2g S6 S5 P5 && bM2 11 M2.SQ M2.TJ S6 S5 P5) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_5 : bM 11 KT MM.TS MM.K2g S6 S5 P5 = true := (Bool.and_eq_true_iff.mp middlePair_5).1
theorem m2_5 : bM2 11 M2.SQ M2.TJ S6 S5 P5 = true := (Bool.and_eq_true_iff.mp middlePair_5).2
theorem m1S_5 : bM1S 11 KT S6 S5 P5 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_5 : bM1D 11 KT S6 S5 P5 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk5 : ChkL 11 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 11 KT S5 S4 P4 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_4 : (bM 11 KT MM.TS MM.K2g S5 S4 P4 && bM2 11 M2.SQ M2.TJ S5 S4 P4) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_4 : bM 11 KT MM.TS MM.K2g S5 S4 P4 = true := (Bool.and_eq_true_iff.mp middlePair_4).1
theorem m2_4 : bM2 11 M2.SQ M2.TJ S5 S4 P4 = true := (Bool.and_eq_true_iff.mp middlePair_4).2
theorem m1S_4 : bM1S 11 KT S5 S4 P4 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_4 : bM1D 11 KT S5 S4 P4 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk4 : ChkL 11 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 11 KT S4 S3 P3 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_3 : (bM 11 KT MM.TS MM.K2g S4 S3 P3 && bM2 11 M2.SQ M2.TJ S4 S3 P3) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_3 : bM 11 KT MM.TS MM.K2g S4 S3 P3 = true := (Bool.and_eq_true_iff.mp middlePair_3).1
theorem m2_3 : bM2 11 M2.SQ M2.TJ S4 S3 P3 = true := (Bool.and_eq_true_iff.mp middlePair_3).2
theorem m1S_3 : bM1S 11 KT S4 S3 P3 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_3 : bM1D 11 KT S4 S3 P3 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk3 : ChkL 11 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 11 KT S3 S2 P2 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_2 : (bM 11 KT MM.TS MM.K2g S3 S2 P2 && bM2 11 M2.SQ M2.TJ S3 S2 P2) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_2 : bM 11 KT MM.TS MM.K2g S3 S2 P2 = true := (Bool.and_eq_true_iff.mp middlePair_2).1
theorem m2_2 : bM2 11 M2.SQ M2.TJ S3 S2 P2 = true := (Bool.and_eq_true_iff.mp middlePair_2).2
theorem m1S_2 : bM1S 11 KT S3 S2 P2 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_2 : bM1D 11 KT S3 S2 P2 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk2 : ChkL 11 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 11 KT S2 S1 P1 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_1 : (bM 11 KT MM.TS MM.K2g S2 S1 P1 && bM2 11 M2.SQ M2.TJ S2 S1 P1) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_1 : bM 11 KT MM.TS MM.K2g S2 S1 P1 = true := (Bool.and_eq_true_iff.mp middlePair_1).1
theorem m2_1 : bM2 11 M2.SQ M2.TJ S2 S1 P1 = true := (Bool.and_eq_true_iff.mp middlePair_1).2
theorem m1S_1 : bM1S 11 KT S2 S1 P1 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_1 : bM1D 11 KT S2 S1 P1 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk1 : ChkL 11 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 11 KT S1 S0 P0 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_0 : (bM 11 KT MM.TS MM.K2g S1 S0 P0 && bM2 11 M2.SQ M2.TJ S1 S0 P0) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_0 : bM 11 KT MM.TS MM.K2g S1 S0 P0 = true := (Bool.and_eq_true_iff.mp middlePair_0).1
theorem m2_0 : bM2 11 M2.SQ M2.TJ S1 S0 P0 = true := (Bool.and_eq_true_iff.mp middlePair_0).2
theorem m1S_0 : bM1S 11 KT S1 S0 P0 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_0 : bM1D 11 KT S1 S0 P0 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk0 : ChkL 11 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R11
