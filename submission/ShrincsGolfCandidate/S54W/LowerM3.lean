-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 3, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R3
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 3 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,62,62,62,66,66,74,40,57,92,89,54] [0,10390034628213954,401055858132426816,971869968347216435] [0,398830480006928,854828280723488658,4226147158036201046] [0,10390034628213954,401055858132426816,971869968347216435] [0,10390034628213954,401055858132426816,971869968347216435] [0,324688582131687,12532995566638338,30370936510850514] [65536,51,65536,50,65538,65539,1,0,2,10,10,22,22,0,0,134,68,99,68,93,35,58,16,3,65537,40,75,65536,26,56,40,68,65536,65536,65536,159074,70,63,68,69,67,75,81,79,99,92,604219] [3,55176432812666883,79606982608158719,3] [65538,51,65539,51,132873,78851,1,0,3,45,43,21,0,40,25,181,106,137,100,130,35,59,16,3,604219,40,75,65536,27,59,41,73,65536,65536,65536,195640,71,68,74,75,72,84,91,89,97,94,448932] [1,43374977801519105,72057594037927935,1] [132873,50,78851,54,156467,66127,0,3,4,43,41,32,23,35,40,191,107,137,100,130,35,60,16,3,448932,39,75,65536,27,59,41,79,65536,65536,65536,168761,76,74,81,78,77,94,101,99,97,95,207859] [1,52550196176879617,72057594037927935,1] [156467,51,66127,52,176021,67467,0,4,5,36,42,32,23,40,37,198,104,134,97,127,36,60,16,3,207859,40,75,65536,27,59,39,83,65536,65536,65536,118366,80,78,87,83,82,104,111,108,96,94,220530] [1,15940633680150529,72057594037927932,1] [176021,51,67467,52,190160,68303,0,5,7,33,41,33,23,40,34,207,103,134,96,127,36,60,16,3,220530,40,74,65536,27,59,40,88,65536,65536,65536,121917,85,82,93,88,86,113,120,118,96,93,226344] [1,20679271097827329,72057594037927933,1] [190160,50,68303,52,199622,68469,0,7,9,31,41,31,25,40,38,217,104,134,97,127,35,59,16,3,226344,39,74,65536,27,59,40,93,65536,65536,65536,121917,90,87,100,93,91,123,130,127,96,93,226938] [1,26593544143634433,72057594037927934,1] [199622,51,68469,52,205597,68534,0,8,10,27,41,31,24,40,39,227,104,134,97,128,35,59,16,3,226938,40,75,65536,27,58,40,97,65536,65536,65536,121917,95,92,106,98,96,133,139,137,97,94,227448] [1,33768201112256513,72057594037927934,1] [205597,51,68534,53,209238,68566,0,10,11,24,40,32,24,40,38,236,103,134,97,127,35,59,16,3,227448,40,75,65536,27,59,41,102,65536,65536,65536,121917,100,97,112,102,101,142,149,147,97,94,227679] [1,43290246686703617,72057594037927935,1] [209238,50,68566,52,211409,68577,0,12,13,22,42,32,24,40,38,246,104,134,97,128,36,60,16,3,227679,40,75,65536,27,59,41,107,65536,65536,65536,121917,105,102,119,107,106,152,158,156,97,94,227754] [1,55545953045708801,72057594037927935,1] [211409,51,68577,52,212687,68581,0,13,14,18,42,32,25,40,39,256,104,134,98,128,36,60,16,3,227754,40,74,65536,27,58,39,112,65536,65536,65536,121917,109,106,125,112,111,162,168,166,96,93,227787] [1,17827773590536193,72057594037927932,1] [212687,50,68581,52,213433,68583,0,15,17,15,41,33,25,40,38,265,103,134,97,128,36,60,16,3,227787,40,74,65536,27,59,40,117,65536,65536,65536,121917,114,111,132,117,115,171,177,176,96,93,227801] [2,22908653119242242,72066733728333821,2] [213433,51,68583,52,213867,68584,0,16,18,11,41,31,23,40,38,275,104,134,98,128,35,59,16,3,227801,40,75,65536,27,59,40,121,262144,82688,65536,121917,119,116,138,122,120,181,187,185,0,0,227806] [2,29468865485537282,72091541459435518,2]
private theorem depthChecks_11 : (bD0 3 KT S12 S11 P11 &&
    (bM 3 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 3 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 3 KT S12 S11 P11 &&
    (bM1D 3 KT S12 S11 P11))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_11 : bD0 3 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 3 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 3 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 3 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 3 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 3 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 3 KT S11 S10 P10 &&
    (bM 3 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 3 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 3 KT S11 S10 P10 &&
    (bM1D 3 KT S11 S10 P10))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_10 : bD0 3 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 3 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 3 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 3 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 3 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 3 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 3 KT S10 S9 P9 &&
    (bM 3 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 3 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 3 KT S10 S9 P9 &&
    (bM1D 3 KT S10 S9 P9))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_9 : bD0 3 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 3 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 3 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 3 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 3 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 3 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 3 KT S9 S8 P8 &&
    (bM 3 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 3 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 3 KT S9 S8 P8 &&
    (bM1D 3 KT S9 S8 P8))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_8 : bD0 3 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 3 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 3 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 3 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 3 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 3 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 3 KT S8 S7 P7 &&
    (bM 3 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 3 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 3 KT S8 S7 P7 &&
    (bM1D 3 KT S8 S7 P7))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_7 : bD0 3 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 3 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 3 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 3 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 3 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 3 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 3 KT S7 S6 P6 &&
    (bM 3 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 3 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 3 KT S7 S6 P6 &&
    (bM1D 3 KT S7 S6 P6))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_6 : bD0 3 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 3 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 3 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 3 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 3 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 3 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 3 KT S6 S5 P5 &&
    (bM 3 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 3 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 3 KT S6 S5 P5 &&
    (bM1D 3 KT S6 S5 P5))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_5 : bD0 3 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 3 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 3 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 3 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 3 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 3 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 3 KT S5 S4 P4 &&
    (bM 3 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 3 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 3 KT S5 S4 P4 &&
    (bM1D 3 KT S5 S4 P4))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_4 : bD0 3 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 3 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 3 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 3 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 3 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 3 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 3 KT S4 S3 P3 &&
    (bM 3 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 3 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 3 KT S4 S3 P3 &&
    (bM1D 3 KT S4 S3 P3))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_3 : bD0 3 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 3 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 3 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 3 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 3 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 3 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 3 KT S3 S2 P2 &&
    (bM 3 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 3 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 3 KT S3 S2 P2 &&
    (bM1D 3 KT S3 S2 P2))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_2 : bD0 3 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 3 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 3 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 3 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 3 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 3 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 3 KT S2 S1 P1 &&
    (bM 3 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 3 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 3 KT S2 S1 P1 &&
    (bM1D 3 KT S2 S1 P1))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_1 : bD0 3 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 3 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 3 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 3 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 3 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 3 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 3 KT S1 S0 P0 &&
    (bM 3 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 3 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 3 KT S1 S0 P0 &&
    (bM1D 3 KT S1 S0 P0))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_0 : bD0 3 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 3 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 3 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 3 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 3 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 3 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R3
