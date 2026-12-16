-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.LowerM15
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 16, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R16
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 16 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,60,60,60,62,62,63,47,55,95,92,52] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998,875230358836278945,893889190856322669,910338821628205176] [0,24926905000433,53426767545218042,264134197377262566,556534383486854760,870941279062802498,1175162125536688204,1455018036439746489,1706099913596330662,1928759726101950596,2125388232737833354,2299033957630519314,2452751632231779290,2589328129293614122,2711194524263818315,2820424167267314307,2918766210126544315] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998,875230358836278945,893889190856322669,910338821628205176] [0,2597508657053489,100263964533106704,242967492086804109,367183683579870794,469950711252457235,554234625564026608,623392709290871485,680398486943363009,727718358222155533,767332585251430842,800801864040619199,829344395901483881,853907865505758998,875230358836278945,893889190856322669,910338821628205176] [0,81172145532922,3133248891659585,7592734127712629,11474490111870963,14685959726639289,17319832048875832,19481022165339734,21262452716980095,22741198694442361,23979143289107214,25025058251269350,25917012371921372,26684620797054969,27350948713633718,27934037214260084,28448088175881412] [65536,54,65536,53,65538,65539,1,0,1,10,10,22,22,0,0,130,68,104,68,104,44,58,16,3,70110,44,75,65536,26,60,33,62,261884,65536,184410,184410,59,57,63,64,63,66,66,66,95,93,196608] [3272227450,56844348254729,1107602497387697,5344555356227287,12728742548276326,22996299264130955,33943453394175824,28378933314894839,19496307478410991,10849091641727827,7719219557444225,8670400580491439,10122565571344060,11641030133412277,13197602603908362,3876008739165188,3] [65538,53,65539,53,132873,82025,1,0,1,36,34,36,0,40,10,162,96,128,96,126,42,60,16,3,196608,46,75,79889,27,61,34,63,242485,89162,163846,213781,60,58,67,68,67,74,76,74,91,89,196608] [5143227708,20521126567863,372662424949742,1395492820424826,3131295655385608,5611903531308587,7435826253668390,6752895975953137,6707436425098316,5446506133119379,4418061405364975,5711863478711167,7258934917720973,9091506651838389,11244767241269790,7369553910204129,2] [132873,53,82025,52,123390,75005,2,0,1,39,37,30,29,37,40,173,99,129,97,126,40,60,16,3,196608,44,74,78322,27,60,35,69,242485,82557,159074,207555,65,63,71,73,72,84,87,84,92,90,196608] [8730466616,29239741393393,488475531561078,1850199416023728,4147225900764643,7513189644746278,9604316173592867,8556452575805054,8756753839941227,7322290781215887,5726477260344230,6814288373627890,8665800220450797,10860845782262030,13441538080223105,7760688455142327,2] [123390,51,75005,53,122527,74270,0,0,1,39,35,27,20,40,37,181,97,128,94,125,41,60,16,3,196608,45,74,75281,27,60,33,73,261884,82557,159074,207555,69,67,77,77,76,93,96,93,92,90,196608] [6875642826,22606551176526,383392137304500,1430217416268881,3214074818118333,5762401141547977,7403147603899607,6587308074352805,6652422987765495,5485766944480778,4283426675955138,5147392600763363,6479029312510353,8037320614841404,9846054518766062,5732778874936661,1] [122527,52,74270,53,121721,74599,0,1,2,35,35,29,19,40,34,189,96,128,93,125,41,59,16,3,196608,45,74,75281,27,61,35,77,261884,82557,163846,207555,74,71,82,81,80,101,104,101,93,90,196608] [7929550320,32557230931780,582801284605008,2227122845559572,5034343781184401,9062057022237113,11968367487461038,10764062181514974,10636524323071928,8586003033466444,6781994898085132,8657009930733608,10954801956903223,13661495438098330,16824277374881622,10440385628490014,1] [121721,52,74599,53,121616,74843,0,2,2,34,36,28,21,40,37,198,97,128,94,125,40,59,16,3,196608,45,75,75281,27,60,34,81,261884,82557,163846,207555,78,76,87,85,85,110,113,110,92,90,196608] [6242502115,25519772653599,457812277059496,1745482489066162,3947752600528512,7112293798609260,9390239143807732,8458703463723127,8386280150899809,6793112141970123,5376225792835729,6860705064132350,8697124518395998,10865823296208627,13406474648865615,8374846639975839,1] [121616,51,74843,52,121559,74839,0,3,4,33,37,29,21,40,38,207,97,128,94,126,41,60,16,3,196608,45,74,75281,27,60,33,86,261884,82557,163846,207555,82,80,93,90,89,119,121,119,92,90,196608] [4859114310,19873458830133,356442959026926,1359245156013461,3073833287851535,5537150275985514,7310986846510054,6584926613460039,6526392796307320,5284726931517742,4181812069743768,5336316525098374,6763450358141816,8448423366658496,10421923099774742,6506281790959853,1] [121559,52,74839,53,121543,74842,0,4,5,30,36,28,22,40,38,216,97,129,95,126,41,59,16,3,196608,45,74,75281,27,61,35,90,261884,82557,163846,207555,87,84,98,94,93,127,130,127,93,90,196608] [7563706345,30952548531400,554998694914656,2116977762056889,4786881806369535,8621870761464561,11384533547430869,10252128286277948,10156878740479187,8221022877024049,6503875802201314,8299192889747197,10516398552116984,13133400190522695,16197692364523485,10103668842510952,1] [121543,52,74842,53,121537,74843,0,5,5,28,36,28,21,40,37,224,97,128,94,125,40,59,16,3,196608,45,75,75281,27,60,34,94,261884,82557,163846,207555,91,89,103,98,98,136,139,136,92,90,196608] [5894908562,24122787506940,432542177911054,1649865456418662,3730687334573781,6719575618293854,8872643160542081,7990169519848095,7916117207626996,6407491665700181,5069211160756661,6468477995361319,8196707206704281,10236604835328363,12625198135628968,7875564831701073,1] [121537,51,74843,52,121535,74843,0,6,7,27,37,29,20,40,37,233,97,128,94,125,41,60,16,3,196608,45,74,75281,27,60,33,99,261884,82557,163846,207555,95,93,109,103,102,145,148,145,92,90,196608] [4593606860,18798068930232,337061881192728,1285686266315564,2907193047299211,5236311874529306,6914124525937235,6226387157634996,6168564010978113,4992887912784985,3950014415490265,5040374056545577,6386970597408966,7976398257002119,9837486595356198,6136378973728204,1] [121535,52,74843,53,121534,74843,0,7,7,24,36,28,22,40,38,242,97,128,94,126,40,59,16,3,196608,45,75,75281,27,60,34,103,261884,82557,163846,207555,100,98,114,107,107,154,156,154,93,91,196608] [7159219003,29297828170697,525323185882544,2003810648265298,4531004271006746,8160998075373483,10775968821467881,9704012509657772,9613723257823528,7781270407844820,6155914754317229,7855217817821778,9953744929174578,12430660857747336,15330850142847318,9562672521281160,1] [121534,51,74843,53,121534,74843,0,9,9,22,36,28,22,40,38,250,96,128,94,125,42,60,16,3,196608,46,75,75281,27,61,34,107,262144,82688,163846,207555,104,102,120,111,111,162,165,162,0,0,196608] [5579075717,22831498516798,409378085523461,1561550745375459,3530967717592542,6359771751237853,8397595973009565,7562212104074037,7491813727407382,6063783924812168,4797165525900526,6121390170315888,7756710811430147,9686866858000928,11946881826742117,7451852806440585,1]

open RowEval
theorem binRows_eq : (P512.binL 16).map CwCut.dtFast = P512.tk 17 binForms := by rfl
theorem weightRows_eq : (CwCut.wHsFast 16 65536).map CwCut.dtFast = P512.tk 17 weightForms := by rfl

private theorem depthChecks_11 : (bD0 16 KT S12 S11 P11 &&
    (bM 16 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 16 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 16 KT S12 S11 P11 &&
    (bM1D 16 KT S12 S11 P11))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_11 : bD0 16 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 16 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 16 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 16 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 16 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 16 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 16 KT S11 S10 P10 &&
    (bM 16 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 16 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 16 KT S11 S10 P10 &&
    (bM1D 16 KT S11 S10 P10))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_10 : bD0 16 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 16 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 16 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 16 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 16 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 16 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 16 KT S10 S9 P9 &&
    (bM 16 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 16 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 16 KT S10 S9 P9 &&
    (bM1D 16 KT S10 S9 P9))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_9 : bD0 16 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 16 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 16 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 16 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 16 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 16 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 16 KT S9 S8 P8 &&
    (bM 16 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 16 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 16 KT S9 S8 P8 &&
    (bM1D 16 KT S9 S8 P8))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_8 : bD0 16 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 16 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 16 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 16 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 16 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 16 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 16 KT S8 S7 P7 &&
    (bM 16 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 16 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 16 KT S8 S7 P7 &&
    (bM1D 16 KT S8 S7 P7))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_7 : bD0 16 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 16 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 16 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 16 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 16 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 16 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 16 KT S7 S6 P6 &&
    (bM 16 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 16 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 16 KT S7 S6 P6 &&
    (bM1D 16 KT S7 S6 P6))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_6 : bD0 16 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 16 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 16 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 16 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 16 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 16 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 16 KT S6 S5 P5 &&
    (bM 16 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 16 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 16 KT S6 S5 P5 &&
    (bM1D 16 KT S6 S5 P5))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_5 : bD0 16 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 16 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 16 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 16 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 16 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 16 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 16 KT S5 S4 P4 &&
    (bM 16 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 16 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 16 KT S5 S4 P4 &&
    (bM1D 16 KT S5 S4 P4))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_4 : bD0 16 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 16 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 16 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 16 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 16 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 16 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 16 KT S4 S3 P3 &&
    (bM 16 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 16 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 16 KT S4 S3 P3 &&
    (bM1D 16 KT S4 S3 P3))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_3 : bD0 16 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 16 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 16 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 16 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 16 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 16 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 16 KT S3 S2 P2 &&
    (bM 16 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 16 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 16 KT S3 S2 P2 &&
    (bM1D 16 KT S3 S2 P2))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_2 : bD0 16 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 16 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 16 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 16 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 16 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 16 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 16 KT S2 S1 P1 &&
    (bM 16 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 16 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 16 KT S2 S1 P1 &&
    (bM1D 16 KT S2 S1 P1))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_1 : bD0 16 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 16 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 16 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 16 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 16 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 16 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 16 KT S1 S0 P0 &&
    (bM 16 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 16 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 16 KT S1 S0 P0 &&
    (bM1D 16 KT S1 S0 P0))))) = true := by
  rw [direct_eq, bMEq, bM2Eq, binRows_eq, weightRows_eq, ts_eq, sq_eq,
       CwCut.bM1S_cut, directM_eq]
  decide +kernel
theorem d0_0 : bD0 16 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 16 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 16 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 16 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 16 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 16 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R16
