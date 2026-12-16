-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 12, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R12
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 12 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,62,62,64,46,55,95,92,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881] [0,24926905000433,53426767545218042,264134197377262566,556534383486854760,870941279062802498,1175162125536688204,1455018036439746489,1706099913596330662,1928759726101950596,2125388232737833354,2299033957630519314,2452751632231779290] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734,21262452716980095,22741198694442361,23979143289107214,25025058251269350,25917012371921372] [65536,54,65536,53,65538,65539,1,0,1,10,10,22,22,0,0,130,68,103,68,102,43,58,16,3,70110,43,75,65536,26,60,34,63,261884,65536,184410,184410,60,58,63,64,63,67,68,67,95,93,196608] [25061172345,28058132359857,546707930241751,2638050087962063,6282859171635881,11350890621807140,17731402145586361,25316486520118091,39025021665982059,48726785131380109,59119579676410071,18379597477635909,3] [65538,52,65539,52,132873,82025,1,0,1,39,37,33,0,40,13,165,98,129,97,127,40,59,16,3,196608,44,75,79889,27,59,35,65,242485,89162,163846,213781,62,60,68,69,68,76,78,76,92,90,196608] [49675338373,26185070113398,467564744306410,1772667328781993,4053016459096537,7482006100089428,12344968282694441,18954890719722628,31506879024059796,42625367944180171,56248811705883147,35933154172391649,2] [132873,52,82025,52,129293,74781,1,0,2,40,38,29,28,37,40,176,100,131,98,127,40,60,16,3,196608,43,75,78322,27,59,34,71,242485,82557,159074,207555,66,66,73,74,72,85,89,86,92,92,196608] [42269478425,17890584110561,289946794698504,1120482702301810,2568485850367301,4727459709132323,7779620942072613,11933400625612023,19833390458937476,26836713947398326,35430036616704453,19683750620424069,2] [129293,51,74781,53,129815,74260,0,1,2,37,35,29,21,40,36,183,98,129,94,125,39,59,16,3,196608,43,75,75281,27,60,35,75,261884,82557,159074,207555,71,70,79,78,77,94,98,95,93,92,196608] [60954222405,25867840971799,425724992317485,1624537342690257,3690810130764258,6740229014781689,10997358922869119,16701972501446305,27486127707891424,36808525521336838,48089398816179479,27059999570727389,1] [129815,52,74260,53,129701,74605,0,2,3,34,36,28,22,40,34,192,98,129,94,125,40,60,16,3,196608,44,75,75281,27,60,34,79,261884,82557,163846,207555,75,74,84,82,81,103,107,104,92,91,196608] [32403258207,16855966089033,297610564716742,1145098731728009,2626339054234961,4839129229892990,7942133205319929,12106832302257232,19973800288266347,26807660843618269,35084901589592376,21161300732105894,1] [129701,51,74605,52,129781,74882,0,3,4,33,37,29,23,40,36,201,98,129,94,126,40,59,16,3,196608,43,74,76786,27,60,35,84,261884,82557,163846,207555,80,78,90,87,86,112,115,112,93,91,196608] [46431157389,24154386524137,426554530959155,1640893960933478,3763168136320543,6933567626121147,11379568292130698,17346675459905125,28618851580971945,38411457657713973,50273457475192850,30338026985543044,1] [129781,52,74882,53,129798,74874,0,4,5,30,36,28,23,40,37,210,98,129,95,126,41,60,16,3,196608,44,75,75281,27,59,34,88,261884,82557,163846,207555,84,83,95,91,90,121,124,121,92,91,196608] [33230269185,17286894205776,305282537026087,1174367391784240,2693186793388924,4961995920555750,8143478090956497,12413119277919106,20478450278129182,27484395967886111,35970249713639102,21704991325554894,1] [129798,51,74874,52,129806,74877,0,5,6,29,37,29,22,40,37,219,98,129,95,126,40,59,16,3,196608,43,74,75281,27,59,35,93,261884,82557,163846,207555,89,87,101,96,95,130,133,130,93,91,196608] [47558517290,24740506237615,436910558553699,1680731518789585,3854372787321034,7101200815882312,11653862876348302,17763215139885180,29303365919992675,39326455223797378,51465780428870058,31051411023343261,1] [129806,52,74877,53,129809,74878,0,6,7,26,36,28,23,40,37,228,98,129,95,126,41,60,16,3,196608,44,75,75281,27,59,34,97,261884,82557,163846,207555,93,92,106,100,99,139,142,139,92,91,196608] [34036927213,17706397146495,312689158278568,1202875964799597,2758511429689910,5082176852540106,8340354087617034,12712541250428752,20971225256632893,28143995652412782,36831057097574908,22220904585684335,1] [129809,51,74878,52,129810,74878,0,7,8,25,37,29,22,40,37,237,98,129,95,126,40,59,16,3,196608,43,74,75281,27,59,35,102,261884,82557,163846,207555,98,96,112,105,104,148,151,148,93,91,196608] [48721931432,25345721914762,447596741279252,1721850284575421,3948652275751737,7274844458769792,11938699345325102,18197177778774066,30018872995883157,40286066274627634,52720785336910579,31807270282152612,1] [129810,51,74878,53,129811,74879,0,9,10,22,36,28,23,40,37,246,98,129,95,126,41,60,16,3,196608,44,75,75281,27,59,34,106,261884,82557,163846,207555,102,101,118,109,108,157,160,157,93,92,196608] [34871505230,18140564720183,320356441287803,1232371865157725,2826149577361994,5206779130337015,8544810990717737,13024120347823163,21485155426036821,28833555817642265,37733274782197097,22764983935908096,1] [129811,52,74879,53,129811,74879,0,10,10,19,37,29,22,40,37,255,98,129,95,126,40,59,16,3,196608,43,74,75281,27,59,35,111,262144,82688,163846,207555,107,105,123,113,113,166,169,166,0,0,196608] [49917030781,25967408393110,458575937523027,1764085453138723,4045504779149311,7453266971553171,12231512482053711,18643426274017673,30754957249410803,41273849192112705,54013316426832980,32586944948890637,1]

open RowEval
theorem binRows_eq : (P512.binL 12).map CwCut.dtFast = P512.tk 13 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 12 65536).map CwCut.dtFast = P512.tk 13 weightForms := by rfl

theorem d0_11 : bD0 12 KT S12 S11 P11 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_11 : (bM 12 KT MM.TS MM.K2g S12 S11 P11 && bM2 12 M2.SQ M2.TJ S12 S11 P11) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_11 : bM 12 KT MM.TS MM.K2g S12 S11 P11 = true := (Bool.and_eq_true_iff.mp middlePair_11).1
theorem m2_11 : bM2 12 M2.SQ M2.TJ S12 S11 P11 = true := (Bool.and_eq_true_iff.mp middlePair_11).2
theorem m1S_11 : bM1S 12 KT S12 S11 P11 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_11 : bM1D 12 KT S12 S11 P11 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk11 : ChkL 12 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 12 KT S11 S10 P10 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_10 : (bM 12 KT MM.TS MM.K2g S11 S10 P10 && bM2 12 M2.SQ M2.TJ S11 S10 P10) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_10 : bM 12 KT MM.TS MM.K2g S11 S10 P10 = true := (Bool.and_eq_true_iff.mp middlePair_10).1
theorem m2_10 : bM2 12 M2.SQ M2.TJ S11 S10 P10 = true := (Bool.and_eq_true_iff.mp middlePair_10).2
theorem m1S_10 : bM1S 12 KT S11 S10 P10 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_10 : bM1D 12 KT S11 S10 P10 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk10 : ChkL 12 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 12 KT S10 S9 P9 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_9 : (bM 12 KT MM.TS MM.K2g S10 S9 P9 && bM2 12 M2.SQ M2.TJ S10 S9 P9) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_9 : bM 12 KT MM.TS MM.K2g S10 S9 P9 = true := (Bool.and_eq_true_iff.mp middlePair_9).1
theorem m2_9 : bM2 12 M2.SQ M2.TJ S10 S9 P9 = true := (Bool.and_eq_true_iff.mp middlePair_9).2
theorem m1S_9 : bM1S 12 KT S10 S9 P9 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_9 : bM1D 12 KT S10 S9 P9 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk9 : ChkL 12 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 12 KT S9 S8 P8 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_8 : (bM 12 KT MM.TS MM.K2g S9 S8 P8 && bM2 12 M2.SQ M2.TJ S9 S8 P8) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_8 : bM 12 KT MM.TS MM.K2g S9 S8 P8 = true := (Bool.and_eq_true_iff.mp middlePair_8).1
theorem m2_8 : bM2 12 M2.SQ M2.TJ S9 S8 P8 = true := (Bool.and_eq_true_iff.mp middlePair_8).2
theorem m1S_8 : bM1S 12 KT S9 S8 P8 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_8 : bM1D 12 KT S9 S8 P8 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk8 : ChkL 12 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 12 KT S8 S7 P7 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_7 : (bM 12 KT MM.TS MM.K2g S8 S7 P7 && bM2 12 M2.SQ M2.TJ S8 S7 P7) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_7 : bM 12 KT MM.TS MM.K2g S8 S7 P7 = true := (Bool.and_eq_true_iff.mp middlePair_7).1
theorem m2_7 : bM2 12 M2.SQ M2.TJ S8 S7 P7 = true := (Bool.and_eq_true_iff.mp middlePair_7).2
theorem m1S_7 : bM1S 12 KT S8 S7 P7 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_7 : bM1D 12 KT S8 S7 P7 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk7 : ChkL 12 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 12 KT S7 S6 P6 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_6 : (bM 12 KT MM.TS MM.K2g S7 S6 P6 && bM2 12 M2.SQ M2.TJ S7 S6 P6) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_6 : bM 12 KT MM.TS MM.K2g S7 S6 P6 = true := (Bool.and_eq_true_iff.mp middlePair_6).1
theorem m2_6 : bM2 12 M2.SQ M2.TJ S7 S6 P6 = true := (Bool.and_eq_true_iff.mp middlePair_6).2
theorem m1S_6 : bM1S 12 KT S7 S6 P6 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_6 : bM1D 12 KT S7 S6 P6 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk6 : ChkL 12 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 12 KT S6 S5 P5 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_5 : (bM 12 KT MM.TS MM.K2g S6 S5 P5 && bM2 12 M2.SQ M2.TJ S6 S5 P5) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_5 : bM 12 KT MM.TS MM.K2g S6 S5 P5 = true := (Bool.and_eq_true_iff.mp middlePair_5).1
theorem m2_5 : bM2 12 M2.SQ M2.TJ S6 S5 P5 = true := (Bool.and_eq_true_iff.mp middlePair_5).2
theorem m1S_5 : bM1S 12 KT S6 S5 P5 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_5 : bM1D 12 KT S6 S5 P5 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk5 : ChkL 12 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 12 KT S5 S4 P4 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_4 : (bM 12 KT MM.TS MM.K2g S5 S4 P4 && bM2 12 M2.SQ M2.TJ S5 S4 P4) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_4 : bM 12 KT MM.TS MM.K2g S5 S4 P4 = true := (Bool.and_eq_true_iff.mp middlePair_4).1
theorem m2_4 : bM2 12 M2.SQ M2.TJ S5 S4 P4 = true := (Bool.and_eq_true_iff.mp middlePair_4).2
theorem m1S_4 : bM1S 12 KT S5 S4 P4 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_4 : bM1D 12 KT S5 S4 P4 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk4 : ChkL 12 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 12 KT S4 S3 P3 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_3 : (bM 12 KT MM.TS MM.K2g S4 S3 P3 && bM2 12 M2.SQ M2.TJ S4 S3 P3) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_3 : bM 12 KT MM.TS MM.K2g S4 S3 P3 = true := (Bool.and_eq_true_iff.mp middlePair_3).1
theorem m2_3 : bM2 12 M2.SQ M2.TJ S4 S3 P3 = true := (Bool.and_eq_true_iff.mp middlePair_3).2
theorem m1S_3 : bM1S 12 KT S4 S3 P3 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_3 : bM1D 12 KT S4 S3 P3 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk3 : ChkL 12 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 12 KT S3 S2 P2 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_2 : (bM 12 KT MM.TS MM.K2g S3 S2 P2 && bM2 12 M2.SQ M2.TJ S3 S2 P2) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_2 : bM 12 KT MM.TS MM.K2g S3 S2 P2 = true := (Bool.and_eq_true_iff.mp middlePair_2).1
theorem m2_2 : bM2 12 M2.SQ M2.TJ S3 S2 P2 = true := (Bool.and_eq_true_iff.mp middlePair_2).2
theorem m1S_2 : bM1S 12 KT S3 S2 P2 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_2 : bM1D 12 KT S3 S2 P2 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk2 : ChkL 12 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 12 KT S2 S1 P1 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_1 : (bM 12 KT MM.TS MM.K2g S2 S1 P1 && bM2 12 M2.SQ M2.TJ S2 S1 P1) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_1 : bM 12 KT MM.TS MM.K2g S2 S1 P1 = true := (Bool.and_eq_true_iff.mp middlePair_1).1
theorem m2_1 : bM2 12 M2.SQ M2.TJ S2 S1 P1 = true := (Bool.and_eq_true_iff.mp middlePair_1).2
theorem m1S_1 : bM1S 12 KT S2 S1 P1 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_1 : bM1D 12 KT S2 S1 P1 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk1 : ChkL 12 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 12 KT S1 S0 P0 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_0 : (bM 12 KT MM.TS MM.K2g S1 S0 P0 && bM2 12 M2.SQ M2.TJ S1 S0 P0) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_0 : bM 12 KT MM.TS MM.K2g S1 S0 P0 = true := (Bool.and_eq_true_iff.mp middlePair_0).1
theorem m2_0 : bM2 12 M2.SQ M2.TJ S1 S0 P0 = true := (Bool.and_eq_true_iff.mp middlePair_0).2
theorem m1S_0 : bM1S 12 KT S1 S0 P0 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_0 : bM1D 12 KT S1 S0 P0 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk0 : ChkL 12 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R12
