-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 14, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R14
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 14 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,62,62,63,47,55,95,92,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998,875230358836278945] [0,24926905000433,53426767545218042,264134197377262566,556534383486854760,870941279062802498,1175162125536688204,1455018036439746489,1706099913596330662,1928759726101950596,2125388232737833354,2299033957630519314,2452751632231779290,2589328129293614122,2711194524263818315] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998,875230358836278945] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998,875230358836278945] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734,21262452716980095,22741198694442361,23979143289107214,25025058251269350,25917012371921372,26684620797054969,27350948713633718] [65536,54,65536,53,65538,65539,1,0,1,10,10,22,22,0,0,130,68,104,68,103,44,58,16,3,70110,43,74,65536,26,60,33,63,261884,65536,184410,184410,59,57,63,64,63,66,67,66,94,92,196608] [13274439860,14022382081568,273223789462178,1318396597834054,3139932862937233,5672741265301725,8861477041253821,12652209374529397,19503216842185340,24351784740126459,29589042535666899,35173171191190095,41003978265535565,12332503806582725,3] [65538,52,65539,52,132873,82025,1,0,2,37,35,35,0,40,11,163,97,128,96,126,41,60,16,3,196608,45,75,79889,27,60,35,64,242485,89162,163846,213781,61,59,68,69,67,75,77,75,92,90,196608] [32005977103,13279190677910,240105229913236,896306982977077,2027387410489166,3702587020178145,6037949289157122,9235877789564151,15351905136230544,20769451794202389,27407551877004133,35433684651155087,45030980123464158,29191055230314354,2] [132873,53,82025,53,126093,74864,1,0,1,38,36,29,28,37,40,174,99,129,97,126,39,59,16,3,196608,43,75,78322,27,59,33,70,242485,82557,159074,207555,65,65,72,73,72,85,88,85,92,92,196608] [28732291713,9003635022365,148281949674566,565105108266524,1288592338818196,2353531238746618,3837321991695460,5838937574309889,9704352716366629,13131034677756310,17335693198504426,22426077549598285,28519472191002975,16126982260692525,2] [126093,51,74864,53,125790,74264,0,1,2,38,36,28,21,40,37,182,97,129,94,125,40,59,16,3,196608,44,74,75281,27,60,34,74,261884,82557,159074,207555,70,68,78,77,76,93,97,94,92,90,196608] [42200689404,13625362617051,227789744605599,857205315562570,1934384174602732,3511553258975867,5675197398068937,8563496862979816,14093419216339417,18873996718945486,24658696533849305,31566463636015022,39724352402590674,22687850502153803,1] [125790,52,74264,52,125267,74600,0,1,2,35,37,27,22,40,35,191,98,129,94,126,40,59,16,3,196608,44,75,75281,27,60,33,78,261884,82557,163846,207555,74,73,83,82,81,102,105,102,92,91,196608] [22673646581,9333416943078,166657502433632,632523118705229,1437206805521961,2623534989204400,4263344221592083,6476344441999557,10685494646117485,14342372333207904,18771636510802633,24064817567687932,30319756832437986,18488174406415934,1] [125267,51,74600,53,125226,74860,0,3,4,34,36,28,21,40,37,200,98,129,95,126,41,60,16,3,196608,45,75,75281,27,60,35,82,261884,82557,163846,207555,79,77,89,86,85,111,114,111,93,91,196608] [33910837051,13962020442359,249352968384462,946176569007445,2149681050035907,3923946875605952,6376335733416431,9686204645714983,15981348496165951,21450602457060082,28075252849729572,35992524575165434,45348912390587295,27665242383357251,1] [125226,52,74860,53,125194,74855,0,4,4,30,36,28,22,40,36,208,97,128,94,125,40,59,16,3,196608,44,74,75281,27,60,34,87,261884,82557,163846,207555,83,81,94,90,90,120,123,120,92,90,196608] [25337330038,10432780765536,186323804748154,707013566851179,1606270211182222,2931925708586279,4764095432272811,7236757806835276,11939339094679725,16024350461610998,20971969105606894,26884424772563781,33871032438291635,20660400506088497,1] [125194,52,74855,52,125185,74856,0,4,5,29,37,29,22,40,37,217,97,128,94,125,41,60,16,3,196608,45,75,75281,27,60,35,91,261884,82557,163846,207555,88,86,99,95,94,129,132,129,93,91,196608] [37862784713,15590781880124,278441586083906,1056570886330356,2400400844235793,4381347528357978,7119041545669599,10813598372220693,17839742819515537,23942499667894451,31333421205742627,40165076788445279,50600299685904714,30860917099225545,1] [125185,51,74856,53,125181,74858,0,6,6,28,36,28,21,40,37,226,97,128,94,125,40,59,16,3,196608,44,74,75281,27,60,34,96,261884,82557,163846,207555,92,90,105,99,99,138,141,138,92,90,196608] [28294808191,11651054101148,208079777122119,789580762130383,1793827527072035,3274180376217988,5320027896751987,8080894583997775,13331361254534026,17891702980958929,23414561706651736,30013881484716501,37811298695725650,23060300789386544,1] [125181,52,74858,52,125180,74858,0,6,7,25,37,29,22,40,37,235,97,129,94,126,41,60,16,3,196608,45,75,75281,27,60,33,100,261884,82557,163846,207555,96,95,110,104,103,146,149,147,92,91,196608] [21145259188,8707091016379,155502609614887,590071351694773,1340565771564354,2446860909397681,3975754075610566,6038969025118198,9962687665262162,13370635117711441,17497799731217813,22429387966404612,28256265983104457,17232688092711190,1] [125180,51,74858,53,125180,74858,0,8,9,24,36,28,21,40,37,244,98,129,95,126,41,60,16,3,196608,45,75,75281,27,60,34,104,261884,82557,163846,207555,101,99,116,108,107,155,158,155,93,91,196608] [31604940336,13014149959709,232423564424848,881956228926346,2003689125436131,3657217738595382,5942387354264567,9026160928639860,14890729200744767,19984368114962045,26153009700758529,33523879980250126,42232922506749239,25756492974362759,1] [125180,52,74858,53,125180,74858,0,9,9,21,37,27,22,40,37,253,98,129,95,126,40,59,16,3,196608,44,74,75281,27,60,34,109,262144,82688,163846,207555,105,103,121,112,112,164,167,164,0,0,196608] [23619375823,9725902061537,173697718497064,659115209925535,1497422621287440,2733158446142412,4440930811935873,6745539721992408,11128318776810529,14934946980947153,19544933299756981,25053392282779318,31561883384637140,19248540190693429,1]

open RowEval
theorem binRows_eq : (P512.binL 14).map CwCut.dtFast = P512.tk 15 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 14 65536).map CwCut.dtFast = P512.tk 15 weightForms := by rfl

private theorem depthChecks_11 : (bD0 14 KT S12 S11 P11 &&
    (bM 14 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 14 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 14 KT S12 S11 P11 &&
    (bM1D 14 KT S12 S11 P11))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_11 : bD0 14 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 14 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 14 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 14 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 14 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 14 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 14 KT S11 S10 P10 &&
    (bM 14 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 14 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 14 KT S11 S10 P10 &&
    (bM1D 14 KT S11 S10 P10))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_10 : bD0 14 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 14 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 14 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 14 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 14 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 14 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 14 KT S10 S9 P9 &&
    (bM 14 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 14 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 14 KT S10 S9 P9 &&
    (bM1D 14 KT S10 S9 P9))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_9 : bD0 14 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 14 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 14 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 14 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 14 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 14 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 14 KT S9 S8 P8 &&
    (bM 14 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 14 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 14 KT S9 S8 P8 &&
    (bM1D 14 KT S9 S8 P8))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_8 : bD0 14 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 14 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 14 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 14 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 14 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 14 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 14 KT S8 S7 P7 &&
    (bM 14 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 14 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 14 KT S8 S7 P7 &&
    (bM1D 14 KT S8 S7 P7))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_7 : bD0 14 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 14 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 14 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 14 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 14 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 14 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 14 KT S7 S6 P6 &&
    (bM 14 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 14 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 14 KT S7 S6 P6 &&
    (bM1D 14 KT S7 S6 P6))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_6 : bD0 14 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 14 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 14 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 14 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 14 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 14 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 14 KT S6 S5 P5 &&
    (bM 14 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 14 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 14 KT S6 S5 P5 &&
    (bM1D 14 KT S6 S5 P5))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_5 : bD0 14 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 14 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 14 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 14 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 14 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 14 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 14 KT S5 S4 P4 &&
    (bM 14 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 14 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 14 KT S5 S4 P4 &&
    (bM1D 14 KT S5 S4 P4))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_4 : bD0 14 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 14 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 14 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 14 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 14 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 14 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 14 KT S4 S3 P3 &&
    (bM 14 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 14 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 14 KT S4 S3 P3 &&
    (bM1D 14 KT S4 S3 P3))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_3 : bD0 14 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 14 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 14 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 14 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 14 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 14 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 14 KT S3 S2 P2 &&
    (bM 14 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 14 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 14 KT S3 S2 P2 &&
    (bM1D 14 KT S3 S2 P2))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_2 : bD0 14 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 14 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 14 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 14 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 14 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 14 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 14 KT S2 S1 P1 &&
    (bM 14 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 14 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 14 KT S2 S1 P1 &&
    (bM1D 14 KT S2 S1 P1))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_1 : bD0 14 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 14 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 14 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 14 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 14 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 14 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 14 KT S1 S0 P0 &&
    (bM 14 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 14 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 14 KT S1 S0 P0 &&
    (bM1D 14 KT S1 S0 P0))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_0 : bD0 14 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 14 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 14 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 14 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 14 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 14 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R14
