-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 13, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R13
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 13 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,62,62,63,47,55,95,92,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998] [0,24926905000433,53426767545218042,264134197377262566,556534383486854760,870941279062802498,1175162125536688204,1455018036439746489,1706099913596330662,1928759726101950596,2125388232737833354,2299033957630519314,2452751632231779290,2589328129293614122] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734,21262452716980095,22741198694442361,23979143289107214,25025058251269350,25917012371921372,26684620797054969] [65536,54,65536,53,65538,65539,1,0,1,10,10,22,22,0,0,130,68,103,68,103,43,58,16,3,70110,43,75,65536,26,59,34,63,261884,65536,184410,184410,60,58,63,64,63,67,67,67,95,93,196608] [26515717704,28050847587264,546565987688509,2637365167286230,6281227944022107,11347943574019279,17726798516566408,25309913564912952,39014894895829510,48714134127232891,59190921821995019,70258493648339490,21452357444941237,3] [65538,52,65539,52,132873,82025,1,0,2,38,36,34,0,40,12,164,97,129,97,127,40,59,16,3,196608,44,74,79889,27,60,34,65,242485,89162,163846,213781,61,59,68,69,67,75,77,76,92,90,196608] [32343005442,13095437100867,233834191511846,886530125918898,2026957418063924,3741832267307496,6173852311951662,9479546096266566,15756931362695795,21317408064861265,28130639807452305,36368524428802442,23240100934982274,2] [132873,53,82025,53,127622,74814,1,0,1,39,37,30,29,37,40,175,100,130,98,126,39,59,16,3,196608,42,74,78322,27,60,35,71,242485,82557,159074,207555,66,65,72,73,72,85,89,85,92,91,196608] [56405371340,17894640518822,290012535569010,1120736754112633,2569068214093238,4728531586187839,7781384848631629,11936106336313305,19837887367948664,26842798749743674,35438069819663788,45843964408208475,25468320393440183,2] [127622,51,74814,52,127690,74262,0,0,1,39,37,27,20,40,37,183,98,129,94,125,40,59,16,3,196608,44,75,75281,27,59,33,74,261884,82557,159074,207555,70,69,78,78,77,94,98,94,92,91,196608] [41066576210,13239116782071,217887147248542,831408408283543,1888959696528481,3449856102730375,5629082878204753,8549390759832151,14069952413153131,18842356236023805,24617289998144898,31513600503392396,17710255469400759,1] [127690,51,74262,53,127351,74602,0,2,3,35,35,29,21,40,34,191,97,128,93,125,41,60,16,3,196608,44,74,75281,27,60,35,79,261884,82557,163846,207555,75,73,84,82,81,103,106,103,93,91,196608] [43768709632,17642175777259,311512190370660,1198502578556740,2748837123040908,5064965642074564,8313048091629386,12672927623701071,20908545397357183,28063026056825925,36728546642421058,47084401495079089,28372024921175488,1] [127351,52,74602,53,127361,74870,0,3,3,32,36,28,22,40,36,200,97,128,94,125,40,59,16,3,196608,44,75,75281,27,60,34,83,261884,82557,163846,207555,79,78,89,86,86,112,115,112,92,91,196608] [32046446598,12919182059868,228162310178601,877643825470585,2012749060007583,3708506079985002,6086606466169270,9278570675268641,15308249689240515,20546571415843647,26891587398363156,34474764869107471,20783822000378653,1] [127361,51,74870,52,127349,74865,0,4,5,31,37,29,21,40,36,209,97,128,94,125,41,60,16,3,196608,45,75,75281,27,60,35,87,261884,82557,163846,207555,84,82,95,91,90,121,124,121,93,91,196608] [46881761769,18901014249460,333809777889310,1284018022403799,2944634193645163,5425334363490408,8904010230272519,13572818866632798,22392011201892178,30052711328424708,39331224073108782,50419523260831526,30393386612130047,1] [127349,52,74865,53,127348,74866,0,5,6,28,36,28,23,40,37,218,97,129,94,125,40,59,16,3,196608,44,74,75281,27,60,34,92,261884,82557,163846,207555,88,86,100,95,94,129,133,130,92,90,196608] [34290091887,13825086029598,244163172372921,939197045839827,2153822884818498,3968198212021510,6512349657687678,9926688905868217,16375998575232739,21977486749109475,28761365856973230,36867797380873321,22221404849537300,1] [127348,51,74866,52,127346,74867,0,6,7,27,37,29,22,40,37,227,98,129,94,126,40,59,16,3,196608,44,75,75281,27,60,35,96,261884,82557,163846,207555,93,91,106,100,99,138,141,138,93,91,196608] [50169728051,20227556022736,357235250614158,1374146188133601,3151267077821829,5805858270539483,9528143338913348,14523519392885835,23959168050927402,32154199483460602,42078920704051185,53938382118940295,32509450788790567,1] [127346,52,74867,53,127346,74867,0,7,8,24,36,28,21,40,37,236,98,129,95,126,41,60,16,3,196608,44,74,75281,27,59,34,101,261884,82557,163846,207555,97,95,111,104,103,147,150,147,93,91,196608] [36702740581,14797967740153,261344459178629,1005290733426182,2305386175128817,4247405746289634,6970499045906616,10624913881804589,17527635783460037,23522721251330999,30783072594451526,39458695084032159,23782060502316476,1] [127346,51,74867,53,127346,74867,0,9,9,23,37,29,22,40,37,245,98,129,95,126,40,59,16,3,196608,44,75,75281,27,59,33,105,261884,82557,163846,207555,101,100,117,108,108,156,159,156,92,91,196608] [26851069457,10825942436311,191195119719382,735454109523985,1686580592951443,3107325543995243,5099482963260600,7772971783475711,12822844526587293,17208663670350141,22520131369873291,28866951591456191,17398250285623244,1] [127346,52,74867,52,127346,74867,0,9,10,20,38,28,21,40,37,254,98,129,95,126,41,60,16,3,196608,44,74,75281,27,59,34,110,262144,82688,163846,207555,106,104,122,113,112,165,168,165,0,0,196608] [39287715549,15840216120959,279751350432895,1076096038518068,2467756791281025,4546548464873154,7461415247229965,11373173493335951,18761988720090240,25179173672811753,32950729293226135,42237170769461269,25456470740515831,1]

open RowEval
theorem binRows_eq : (P512.binL 13).map CwCut.dtFast = P512.tk 14 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 13 65536).map CwCut.dtFast = P512.tk 14 weightForms := by rfl

theorem d0_11 : bD0 13 KT S12 S11 P11 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_11 : (bM 13 KT MM.TS MM.K2g S12 S11 P11 && bM2 13 M2.SQ M2.TJ S12 S11 P11) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_11 : bM 13 KT MM.TS MM.K2g S12 S11 P11 = true := (Bool.and_eq_true_iff.mp middlePair_11).1
theorem m2_11 : bM2 13 M2.SQ M2.TJ S12 S11 P11 = true := (Bool.and_eq_true_iff.mp middlePair_11).2
theorem m1S_11 : bM1S 13 KT S12 S11 P11 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_11 : bM1D 13 KT S12 S11 P11 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk11 : ChkL 13 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 13 KT S11 S10 P10 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_10 : (bM 13 KT MM.TS MM.K2g S11 S10 P10 && bM2 13 M2.SQ M2.TJ S11 S10 P10) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_10 : bM 13 KT MM.TS MM.K2g S11 S10 P10 = true := (Bool.and_eq_true_iff.mp middlePair_10).1
theorem m2_10 : bM2 13 M2.SQ M2.TJ S11 S10 P10 = true := (Bool.and_eq_true_iff.mp middlePair_10).2
theorem m1S_10 : bM1S 13 KT S11 S10 P10 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_10 : bM1D 13 KT S11 S10 P10 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk10 : ChkL 13 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 13 KT S10 S9 P9 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_9 : (bM 13 KT MM.TS MM.K2g S10 S9 P9 && bM2 13 M2.SQ M2.TJ S10 S9 P9) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_9 : bM 13 KT MM.TS MM.K2g S10 S9 P9 = true := (Bool.and_eq_true_iff.mp middlePair_9).1
theorem m2_9 : bM2 13 M2.SQ M2.TJ S10 S9 P9 = true := (Bool.and_eq_true_iff.mp middlePair_9).2
theorem m1S_9 : bM1S 13 KT S10 S9 P9 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_9 : bM1D 13 KT S10 S9 P9 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk9 : ChkL 13 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 13 KT S9 S8 P8 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_8 : (bM 13 KT MM.TS MM.K2g S9 S8 P8 && bM2 13 M2.SQ M2.TJ S9 S8 P8) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_8 : bM 13 KT MM.TS MM.K2g S9 S8 P8 = true := (Bool.and_eq_true_iff.mp middlePair_8).1
theorem m2_8 : bM2 13 M2.SQ M2.TJ S9 S8 P8 = true := (Bool.and_eq_true_iff.mp middlePair_8).2
theorem m1S_8 : bM1S 13 KT S9 S8 P8 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_8 : bM1D 13 KT S9 S8 P8 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk8 : ChkL 13 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 13 KT S8 S7 P7 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_7 : (bM 13 KT MM.TS MM.K2g S8 S7 P7 && bM2 13 M2.SQ M2.TJ S8 S7 P7) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_7 : bM 13 KT MM.TS MM.K2g S8 S7 P7 = true := (Bool.and_eq_true_iff.mp middlePair_7).1
theorem m2_7 : bM2 13 M2.SQ M2.TJ S8 S7 P7 = true := (Bool.and_eq_true_iff.mp middlePair_7).2
theorem m1S_7 : bM1S 13 KT S8 S7 P7 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_7 : bM1D 13 KT S8 S7 P7 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk7 : ChkL 13 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 13 KT S7 S6 P6 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_6 : (bM 13 KT MM.TS MM.K2g S7 S6 P6 && bM2 13 M2.SQ M2.TJ S7 S6 P6) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_6 : bM 13 KT MM.TS MM.K2g S7 S6 P6 = true := (Bool.and_eq_true_iff.mp middlePair_6).1
theorem m2_6 : bM2 13 M2.SQ M2.TJ S7 S6 P6 = true := (Bool.and_eq_true_iff.mp middlePair_6).2
theorem m1S_6 : bM1S 13 KT S7 S6 P6 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_6 : bM1D 13 KT S7 S6 P6 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk6 : ChkL 13 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 13 KT S6 S5 P5 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_5 : (bM 13 KT MM.TS MM.K2g S6 S5 P5 && bM2 13 M2.SQ M2.TJ S6 S5 P5) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_5 : bM 13 KT MM.TS MM.K2g S6 S5 P5 = true := (Bool.and_eq_true_iff.mp middlePair_5).1
theorem m2_5 : bM2 13 M2.SQ M2.TJ S6 S5 P5 = true := (Bool.and_eq_true_iff.mp middlePair_5).2
theorem m1S_5 : bM1S 13 KT S6 S5 P5 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_5 : bM1D 13 KT S6 S5 P5 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk5 : ChkL 13 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 13 KT S5 S4 P4 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_4 : (bM 13 KT MM.TS MM.K2g S5 S4 P4 && bM2 13 M2.SQ M2.TJ S5 S4 P4) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_4 : bM 13 KT MM.TS MM.K2g S5 S4 P4 = true := (Bool.and_eq_true_iff.mp middlePair_4).1
theorem m2_4 : bM2 13 M2.SQ M2.TJ S5 S4 P4 = true := (Bool.and_eq_true_iff.mp middlePair_4).2
theorem m1S_4 : bM1S 13 KT S5 S4 P4 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_4 : bM1D 13 KT S5 S4 P4 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk4 : ChkL 13 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 13 KT S4 S3 P3 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_3 : (bM 13 KT MM.TS MM.K2g S4 S3 P3 && bM2 13 M2.SQ M2.TJ S4 S3 P3) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_3 : bM 13 KT MM.TS MM.K2g S4 S3 P3 = true := (Bool.and_eq_true_iff.mp middlePair_3).1
theorem m2_3 : bM2 13 M2.SQ M2.TJ S4 S3 P3 = true := (Bool.and_eq_true_iff.mp middlePair_3).2
theorem m1S_3 : bM1S 13 KT S4 S3 P3 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_3 : bM1D 13 KT S4 S3 P3 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk3 : ChkL 13 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 13 KT S3 S2 P2 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_2 : (bM 13 KT MM.TS MM.K2g S3 S2 P2 && bM2 13 M2.SQ M2.TJ S3 S2 P2) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_2 : bM 13 KT MM.TS MM.K2g S3 S2 P2 = true := (Bool.and_eq_true_iff.mp middlePair_2).1
theorem m2_2 : bM2 13 M2.SQ M2.TJ S3 S2 P2 = true := (Bool.and_eq_true_iff.mp middlePair_2).2
theorem m1S_2 : bM1S 13 KT S3 S2 P2 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_2 : bM1D 13 KT S3 S2 P2 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk2 : ChkL 13 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 13 KT S2 S1 P1 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_1 : (bM 13 KT MM.TS MM.K2g S2 S1 P1 && bM2 13 M2.SQ M2.TJ S2 S1 P1) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_1 : bM 13 KT MM.TS MM.K2g S2 S1 P1 = true := (Bool.and_eq_true_iff.mp middlePair_1).1
theorem m2_1 : bM2 13 M2.SQ M2.TJ S2 S1 P1 = true := (Bool.and_eq_true_iff.mp middlePair_1).2
theorem m1S_1 : bM1S 13 KT S2 S1 P1 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_1 : bM1D 13 KT S2 S1 P1 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk1 : ChkL 13 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 13 KT S1 S0 P0 = true := by
  rw [direct_eq]
  decide +kernel
private theorem middlePair_0 : (bM 13 KT MM.TS MM.K2g S1 S0 P0 && bM2 13 M2.SQ M2.TJ S1 S0 P0) = true := by
  rw [bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq]
  decide +kernel
theorem mm_0 : bM 13 KT MM.TS MM.K2g S1 S0 P0 = true := (Bool.and_eq_true_iff.mp middlePair_0).1
theorem m2_0 : bM2 13 M2.SQ M2.TJ S1 S0 P0 = true := (Bool.and_eq_true_iff.mp middlePair_0).2
theorem m1S_0 : bM1S 13 KT S1 S0 P0 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_0 : bM1D 13 KT S1 S0 P0 = true := by
  rw [directM_eq]
  decide +kernel
theorem chk0 : ChkL 13 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R13
