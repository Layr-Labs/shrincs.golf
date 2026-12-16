-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 2, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R2
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 2 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,63,63,63,68,68,79,37,58,90,87,55] [0,20780069256427908,802111716264853632] [0,1595321920027712,3419313122893954632] [0,20780069256427908,802111716264853632] [0,20780069256427908,802111716264853632] [0,649377164263373,25065991133276676] [65536,49,65536,48,65538,65539,1,0,3,10,10,22,22,0,0,136,68,97,68,90,30,58,16,3,65537,38,74,65536,25,56,40,71,65536,65536,65536,65536,73,65,71,72,69,79,86,86,100,92,604219] [3,64252001871288422,3] [65538,51,65539,52,132873,66711,0,0,3,46,44,16,0,40,30,188,109,140,102,132,32,59,16,3,604219,38,74,65536,27,56,41,77,65536,65536,65536,65536,76,71,77,77,74,88,96,96,97,92,381225] [2,63463957165680594,2] [132873,50,66711,51,162194,70486,0,1,5,42,42,29,22,31,40,196,108,138,100,130,33,60,16,3,381225,38,75,65536,27,56,39,82,65536,65536,65536,65536,80,77,84,83,79,98,106,105,95,92,348299] [2,32287617621810128,2] [162194,51,70486,51,190429,70429,0,1,6,39,41,30,23,37,40,207,109,139,101,132,33,60,16,3,348299,37,75,65536,27,55,39,88,65536,65536,65536,65536,85,83,90,89,84,108,115,115,95,93,313927] [2,35273911346221372,2] [190429,50,70429,52,215019,68528,0,3,8,39,41,29,23,40,40,219,111,141,104,134,33,60,16,3,313927,36,75,65536,27,56,40,94,65536,65536,65536,65536,90,89,97,94,89,118,125,125,95,94,266117] [2,38654799066978184,2] [215019,51,68528,52,234834,67223,0,4,10,35,41,29,23,40,38,229,111,142,104,134,34,60,16,3,266117,35,74,65536,27,56,40,100,65536,65536,65536,65536,95,94,103,99,93,127,135,134,95,94,236221] [2,42376921244220192,2] [234834,50,67223,52,249780,66760,0,6,12,33,41,29,24,40,37,239,112,142,104,135,32,59,16,3,236221,34,74,65536,27,55,40,105,65536,65536,65536,65536,100,99,110,104,98,137,144,144,95,94,225628] [2,46463811686299849,2] [249780,51,66760,52,260499,66629,0,7,13,29,41,29,23,40,36,249,112,142,105,135,32,59,16,3,225628,34,74,65536,27,55,40,110,65536,65536,65536,65536,105,104,116,109,103,147,154,154,95,94,222663] [2,50946185656072969,2] [260499,50,66629,52,267912,66595,0,9,15,26,40,30,22,40,34,258,111,142,104,134,32,59,16,3,222663,34,74,65536,27,56,41,115,65536,65536,65536,65536,110,109,123,114,108,156,164,164,96,95,221894] [2,55861328470432408,2] [267912,51,66595,53,272911,66586,0,11,16,22,40,30,22,40,34,268,112,142,104,134,33,60,16,3,221894,34,74,65536,27,56,41,120,65536,65536,65536,65536,115,114,129,118,113,166,174,173,96,95,221698] [2,61250738105282358,2] [272911,50,66586,52,276225,66584,0,13,18,20,42,30,23,40,35,278,112,142,104,135,33,60,16,3,221698,35,75,65536,27,55,39,124,65536,65536,65536,65536,119,119,136,123,118,176,183,183,95,95,221649] [2,33580111322125372,2] [276225,50,66584,52,278397,66584,0,15,20,16,42,30,23,40,35,288,112,142,105,135,33,60,16,3,221649,35,75,65536,27,55,39,129,262144,82688,65536,65536,124,124,143,128,123,186,193,193,0,0,221636] [2,36819897318504183,2]
private theorem depthChecks_11 : (bD0 2 KT S12 S11 P11 &&
    (bM 2 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 2 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 2 KT S12 S11 P11 &&
    (bM1D 2 KT S12 S11 P11))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_11 : bD0 2 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 2 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 2 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 2 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 2 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 2 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 2 KT S11 S10 P10 &&
    (bM 2 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 2 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 2 KT S11 S10 P10 &&
    (bM1D 2 KT S11 S10 P10))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_10 : bD0 2 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 2 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 2 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 2 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 2 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 2 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 2 KT S10 S9 P9 &&
    (bM 2 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 2 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 2 KT S10 S9 P9 &&
    (bM1D 2 KT S10 S9 P9))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_9 : bD0 2 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 2 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 2 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 2 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 2 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 2 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 2 KT S9 S8 P8 &&
    (bM 2 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 2 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 2 KT S9 S8 P8 &&
    (bM1D 2 KT S9 S8 P8))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_8 : bD0 2 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 2 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 2 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 2 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 2 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 2 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 2 KT S8 S7 P7 &&
    (bM 2 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 2 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 2 KT S8 S7 P7 &&
    (bM1D 2 KT S8 S7 P7))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_7 : bD0 2 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 2 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 2 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 2 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 2 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 2 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 2 KT S7 S6 P6 &&
    (bM 2 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 2 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 2 KT S7 S6 P6 &&
    (bM1D 2 KT S7 S6 P6))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_6 : bD0 2 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 2 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 2 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 2 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 2 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 2 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 2 KT S6 S5 P5 &&
    (bM 2 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 2 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 2 KT S6 S5 P5 &&
    (bM1D 2 KT S6 S5 P5))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_5 : bD0 2 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 2 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 2 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 2 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 2 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 2 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 2 KT S5 S4 P4 &&
    (bM 2 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 2 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 2 KT S5 S4 P4 &&
    (bM1D 2 KT S5 S4 P4))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_4 : bD0 2 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 2 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 2 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 2 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 2 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 2 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 2 KT S4 S3 P3 &&
    (bM 2 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 2 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 2 KT S4 S3 P3 &&
    (bM1D 2 KT S4 S3 P3))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_3 : bD0 2 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 2 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 2 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 2 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 2 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 2 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 2 KT S3 S2 P2 &&
    (bM 2 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 2 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 2 KT S3 S2 P2 &&
    (bM1D 2 KT S3 S2 P2))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_2 : bD0 2 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 2 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 2 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 2 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 2 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 2 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 2 KT S2 S1 P1 &&
    (bM 2 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 2 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 2 KT S2 S1 P1 &&
    (bM1D 2 KT S2 S1 P1))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_1 : bD0 2 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 2 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 2 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 2 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 2 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 2 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 2 KT S1 S0 P0 &&
    (bM 2 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 2 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 2 KT S1 S0 P0 &&
    (bM1D 2 KT S1 S0 P0))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_0 : bD0 2 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 2 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 2 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 2 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 2 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 2 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R2
