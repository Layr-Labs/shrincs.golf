-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 5, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R5
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 5 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,61,61,61,64,64,67,45,56,93,90,53] [0,5195017314106977,200527929066213408,485934984173608218,734367367159741587,939901422504914470] [0,99707620001732,213707070180872165,1056536789509050262,2226137533947419038,3483765116251209991] [0,5195017314106977,200527929066213408,485934984173608218,734367367159741587,939901422504914470] [0,5195017314106977,200527929066213408,485934984173608218,734367367159741587,939901422504914470] [0,162344291065844,6266497783319169,15185468255425257,22948980223741925,29371919453278578] [65536,52,65536,51,65538,65539,1,0,1,10,10,22,22,0,0,132,68,100,68,97,39,58,16,3,65537,41,75,65536,26,57,38,66,261884,65536,65536,184410,65,61,66,67,66,72,75,73,96,92,604219] [3,3908922701326001,32129385033237262,46416483061212829,12196064656660406,3] [65538,51,65539,51,132873,74496,1,0,3,40,38,28,0,40,18,172,100,131,97,126,39,60,16,3,604219,43,75,86474,27,57,37,69,224523,65536,65536,333064,67,64,72,73,70,81,86,83,95,92,293660] [2,3041897218594962,23389072325446997,33756479484833311,14507220590701617,2] [132873,51,74496,54,147457,65536,0,2,3,40,38,34,26,40,40,184,103,134,98,127,38,59,16,3,293660,40,74,76786,27,58,38,76,224523,65536,65536,233605,72,70,78,76,75,90,97,92,96,94,205650] [1,4795424325050472,36335488170321826,52080683000132530,22069427124140433,1] [147457,51,65536,53,157513,66520,0,4,4,33,37,33,20,40,33,189,99,129,92,124,39,60,16,3,205650,42,75,72358,27,58,37,79,224523,65536,65536,201510,76,74,84,80,80,100,105,101,96,94,213166] [1,2793925644906223,21185637942821941,30367855427018262,12818755543380362,1] [157513,51,66520,53,163200,68900,0,6,6,29,37,35,22,40,31,197,97,128,92,124,40,60,16,3,213166,43,75,72358,27,57,37,83,242485,65536,65536,201510,81,78,90,84,84,109,113,110,96,93,226168] [1,3372044639899819,25580864398780001,36679969203909252,15518650539634205,1] [163200,51,68900,52,166292,69766,0,7,7,27,39,33,25,40,36,207,98,128,94,125,38,59,16,3,226168,42,74,73805,27,57,38,88,242485,65536,65536,207555,86,82,96,89,89,119,122,120,96,92,227048] [1,4048520079589772,30834293059543673,44288716747286771,18830542476469334,1] [166292,51,69766,52,167892,69793,0,8,8,24,38,34,25,40,37,216,97,128,94,125,39,59,16,3,227048,43,75,73805,27,58,37,92,242485,65536,65536,207555,90,87,102,94,94,128,131,129,96,93,225401] [1,2441829766502751,18597803333947598,26713009003001460,11357304239588333,1] [167892,51,69793,53,168708,70012,0,10,9,21,37,35,23,40,36,225,97,127,94,125,39,60,16,3,225401,43,75,73805,27,57,37,97,242485,65536,65536,207555,95,92,108,98,99,138,140,139,96,93,228774] [1,2942229411267649,22409353924735839,32188031881378478,13685412979646022,1] [168708,51,70012,52,169120,70124,0,11,11,19,39,33,24,40,37,235,97,128,95,126,40,60,16,3,228774,43,74,73805,27,58,38,102,242485,65536,65536,207555,100,96,114,103,103,147,149,148,96,92,229067] [1,3545006166143091,27000403073107836,38782386026428797,16489258435443374,1] [169120,50,70124,52,169327,70148,0,13,13,16,38,34,25,40,37,244,97,128,95,125,38,59,16,3,229067,43,75,73805,27,57,38,106,242485,65536,65536,207555,105,101,121,108,108,156,159,158,97,93,229295] [1,4271415216188926,32533124549265416,46729517624488213,19868368361036932,1] [169327,51,70148,53,169431,70199,0,15,14,12,38,34,23,40,37,254,98,128,95,126,39,60,16,3,229295,43,75,73805,27,58,37,111,242485,65536,65536,207555,109,106,127,112,113,166,168,167,96,93,230127] [1,2573271704066085,19599259075348059,28151757533712451,11969524204596971,1] [169431,51,70199,52,169483,70234,0,16,16,9,39,35,24,40,37,263,97,128,95,126,40,60,16,3,230127,43,74,73805,27,58,38,116,262144,82688,65536,213781,114,110,133,117,117,175,177,176,0,0,230330] [1,3100460143259997,23614593747524000,33919249424435295,14421757632066584,1]
private theorem depthChecks_11 : (bD0 5 KT S12 S11 P11 &&
    (bM 5 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 5 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 5 KT S12 S11 P11 &&
    (bM1D 5 KT S12 S11 P11))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_11 : bD0 5 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 5 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 5 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 5 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 5 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 5 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 5 KT S11 S10 P10 &&
    (bM 5 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 5 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 5 KT S11 S10 P10 &&
    (bM1D 5 KT S11 S10 P10))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_10 : bD0 5 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 5 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 5 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 5 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 5 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 5 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 5 KT S10 S9 P9 &&
    (bM 5 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 5 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 5 KT S10 S9 P9 &&
    (bM1D 5 KT S10 S9 P9))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_9 : bD0 5 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 5 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 5 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 5 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 5 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 5 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 5 KT S9 S8 P8 &&
    (bM 5 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 5 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 5 KT S9 S8 P8 &&
    (bM1D 5 KT S9 S8 P8))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_8 : bD0 5 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 5 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 5 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 5 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 5 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 5 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 5 KT S8 S7 P7 &&
    (bM 5 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 5 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 5 KT S8 S7 P7 &&
    (bM1D 5 KT S8 S7 P7))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_7 : bD0 5 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 5 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 5 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 5 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 5 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 5 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 5 KT S7 S6 P6 &&
    (bM 5 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 5 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 5 KT S7 S6 P6 &&
    (bM1D 5 KT S7 S6 P6))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_6 : bD0 5 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 5 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 5 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 5 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 5 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 5 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 5 KT S6 S5 P5 &&
    (bM 5 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 5 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 5 KT S6 S5 P5 &&
    (bM1D 5 KT S6 S5 P5))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_5 : bD0 5 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 5 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 5 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 5 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 5 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 5 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 5 KT S5 S4 P4 &&
    (bM 5 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 5 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 5 KT S5 S4 P4 &&
    (bM1D 5 KT S5 S4 P4))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_4 : bD0 5 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 5 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 5 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 5 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 5 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 5 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 5 KT S4 S3 P3 &&
    (bM 5 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 5 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 5 KT S4 S3 P3 &&
    (bM1D 5 KT S4 S3 P3))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_3 : bD0 5 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 5 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 5 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 5 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 5 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 5 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 5 KT S3 S2 P2 &&
    (bM 5 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 5 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 5 KT S3 S2 P2 &&
    (bM1D 5 KT S3 S2 P2))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_2 : bD0 5 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 5 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 5 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 5 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 5 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 5 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 5 KT S2 S1 P1 &&
    (bM 5 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 5 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 5 KT S2 S1 P1 &&
    (bM1D 5 KT S2 S1 P1))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_1 : bD0 5 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 5 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 5 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 5 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 5 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 5 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 5 KT S1 S0 P0 &&
    (bM 5 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 5 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 5 KT S1 S0 P0 &&
    (bM1D 5 KT S1 S0 P0))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_0 : bD0 5 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 5 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 5 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 5 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 5 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 5 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R5
