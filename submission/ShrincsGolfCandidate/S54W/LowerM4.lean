-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.Hints
import ShrincsGolfCandidate.Match.CodeWTG
/-! Load 4, 91-bit terminal law: the integers of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R4
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
pair54 4 KT MM.TS M2.SQ M2.TJ MM.K2g [65536,65536,61,61,61,65,65,69,43,56,92,89,53] [0,5195017314106977,200527929066213408,485934984173608218,734367367159741587] [0,199415240003464,427414140361744329,2113073579018100523,4452275067894838075] [0,5195017314106977,200527929066213408,485934984173608218,734367367159741587] [0,5195017314106977,200527929066213408,485934984173608218,734367367159741587] [0,162344291065844,6266497783319169,15185468255425257,22948980223741925] [65536,51,65536,50,65538,65539,1,0,2,10,10,22,22,0,0,132,67,99,67,95,37,57,16,3,65537,40,75,65536,26,57,40,67,261884,65536,65536,184410,67,62,67,68,66,73,77,75,97,92,604219] [3,7230932516320751,70549403781537250,44646176498568925,3] [65538,51,65539,51,132873,76177,1,0,3,41,39,25,0,40,21,175,102,133,98,127,38,59,16,3,604219,41,75,65536,27,57,39,71,224523,65536,65536,255266,69,66,73,74,71,82,88,84,96,93,335476] [2,6163305437032942,56325989525301948,47547267885592553,2] [132873,51,76177,54,151618,65536,0,2,3,40,38,34,26,38,40,186,104,134,98,127,38,60,16,3,335476,40,75,65536,27,57,38,77,224523,65536,65536,207555,73,72,79,77,76,92,99,94,96,95,206007] [1,4163770255038406,37841769512586968,31679069693219549,1] [151618,51,65536,53,165530,66234,0,4,5,34,38,34,24,40,36,192,100,131,93,124,38,60,16,3,206007,41,74,65536,27,57,38,81,224523,65536,65536,184410,78,75,85,81,80,101,108,104,96,93,215277] [1,4743859450822623,43151075579295626,36076426459348131,1] [165530,51,66234,52,174301,68322,0,5,6,31,39,33,24,40,33,201,100,130,93,125,37,59,16,3,215277,41,75,65536,27,58,39,85,242485,65536,65536,189942,83,80,91,86,85,111,116,113,96,93,224593] [1,5538162249244854,50368858802945551,42109404678881604,1] [174301,50,68322,52,179497,68989,0,7,8,29,39,33,25,40,38,211,100,131,95,125,37,59,16,3,224593,41,74,65536,27,57,39,90,242485,65536,65536,189942,88,84,98,91,90,120,126,123,97,93,226078] [1,6357534063575807,58001477407047322,48771071250118485,1] [179497,51,68989,53,182423,69205,0,9,9,24,38,34,26,40,38,220,100,130,94,125,38,60,16,3,226078,42,75,65536,27,58,38,94,242485,65536,65536,189942,92,89,104,95,95,130,135,132,96,93,226831] [1,3711362370679045,33859835451803544,28471175104884462,1] [182423,51,69205,52,184033,69325,0,10,10,22,40,34,24,40,38,230,100,130,95,126,38,60,16,3,226831,42,75,65536,27,57,38,99,242485,65536,65536,189942,97,94,110,100,100,140,144,142,96,93,227309] [1,4332741050614216,39528917835253759,33238055130764532,1] [184033,51,69325,52,184906,69335,0,11,12,19,39,33,25,40,38,239,99,130,95,125,39,60,16,3,227309,42,75,65536,27,57,38,104,242485,65536,65536,189942,102,99,116,105,104,149,154,151,96,93,227274] [1,5057722892570899,46143093384043679,38799173823989660,1] [184906,50,69335,52,185376,69351,0,13,14,17,39,33,25,40,38,249,100,130,95,126,37,59,16,3,227274,41,74,65536,27,57,39,109,242485,65536,65536,189942,107,103,123,110,109,159,163,161,97,93,227467] [1,5904383583676986,53867400065009926,45294046505751311,1] [185376,51,69351,53,185628,69362,0,15,15,12,38,34,26,40,38,258,99,130,95,125,38,59,16,3,227467,41,74,65536,27,57,37,114,242485,65536,65536,189942,111,108,129,114,114,168,173,170,96,93,227529] [1,3446432833706676,31442783368115609,26438473124426642,1] [185628,51,69362,52,185763,69365,0,16,16,10,40,34,24,40,38,268,100,130,95,126,38,60,16,3,227529,42,75,65536,27,57,38,118,262144,82688,65536,189942,116,113,135,119,119,178,182,180,0,0,227539] [1,4023419389139313,36706794930076357,30864700368684188,1]
private theorem depthChecks_11 : (bD0 4 KT S12 S11 P11 &&
    (bM 4 KT MM.TS MM.K2g S12 S11 P11 &&
    (bM2 4 M2.SQ M2.TJ S12 S11 P11 &&
    (bM1S 4 KT S12 S11 P11 &&
    (bM1D 4 KT S12 S11 P11))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_11 : bD0 4 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_11).1
theorem mm_11 : bM 4 KT MM.TS MM.K2g S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).1
theorem m2_11 : bM2 4 M2.SQ M2.TJ S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).1
theorem m1S_11 : bM1S 4 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).1
theorem m1D_11 : bM1D 4 KT S12 S11 P11 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_11).2).2).2).2
theorem chk11 : ChkL 4 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
private theorem depthChecks_10 : (bD0 4 KT S11 S10 P10 &&
    (bM 4 KT MM.TS MM.K2g S11 S10 P10 &&
    (bM2 4 M2.SQ M2.TJ S11 S10 P10 &&
    (bM1S 4 KT S11 S10 P10 &&
    (bM1D 4 KT S11 S10 P10))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_10 : bD0 4 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_10).1
theorem mm_10 : bM 4 KT MM.TS MM.K2g S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).1
theorem m2_10 : bM2 4 M2.SQ M2.TJ S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).1
theorem m1S_10 : bM1S 4 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).1
theorem m1D_10 : bM1D 4 KT S11 S10 P10 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_10).2).2).2).2
theorem chk10 : ChkL 4 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
private theorem depthChecks_9 : (bD0 4 KT S10 S9 P9 &&
    (bM 4 KT MM.TS MM.K2g S10 S9 P9 &&
    (bM2 4 M2.SQ M2.TJ S10 S9 P9 &&
    (bM1S 4 KT S10 S9 P9 &&
    (bM1D 4 KT S10 S9 P9))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_9 : bD0 4 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_9).1
theorem mm_9 : bM 4 KT MM.TS MM.K2g S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).1
theorem m2_9 : bM2 4 M2.SQ M2.TJ S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).1
theorem m1S_9 : bM1S 4 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).1
theorem m1D_9 : bM1D 4 KT S10 S9 P9 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_9).2).2).2).2
theorem chk9 : ChkL 4 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
private theorem depthChecks_8 : (bD0 4 KT S9 S8 P8 &&
    (bM 4 KT MM.TS MM.K2g S9 S8 P8 &&
    (bM2 4 M2.SQ M2.TJ S9 S8 P8 &&
    (bM1S 4 KT S9 S8 P8 &&
    (bM1D 4 KT S9 S8 P8))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_8 : bD0 4 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_8).1
theorem mm_8 : bM 4 KT MM.TS MM.K2g S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).1
theorem m2_8 : bM2 4 M2.SQ M2.TJ S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).1
theorem m1S_8 : bM1S 4 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).1
theorem m1D_8 : bM1D 4 KT S9 S8 P8 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_8).2).2).2).2
theorem chk8 : ChkL 4 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
private theorem depthChecks_7 : (bD0 4 KT S8 S7 P7 &&
    (bM 4 KT MM.TS MM.K2g S8 S7 P7 &&
    (bM2 4 M2.SQ M2.TJ S8 S7 P7 &&
    (bM1S 4 KT S8 S7 P7 &&
    (bM1D 4 KT S8 S7 P7))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_7 : bD0 4 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_7).1
theorem mm_7 : bM 4 KT MM.TS MM.K2g S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).1
theorem m2_7 : bM2 4 M2.SQ M2.TJ S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).1
theorem m1S_7 : bM1S 4 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).1
theorem m1D_7 : bM1D 4 KT S8 S7 P7 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_7).2).2).2).2
theorem chk7 : ChkL 4 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
private theorem depthChecks_6 : (bD0 4 KT S7 S6 P6 &&
    (bM 4 KT MM.TS MM.K2g S7 S6 P6 &&
    (bM2 4 M2.SQ M2.TJ S7 S6 P6 &&
    (bM1S 4 KT S7 S6 P6 &&
    (bM1D 4 KT S7 S6 P6))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_6 : bD0 4 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_6).1
theorem mm_6 : bM 4 KT MM.TS MM.K2g S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).1
theorem m2_6 : bM2 4 M2.SQ M2.TJ S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).1
theorem m1S_6 : bM1S 4 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).1
theorem m1D_6 : bM1D 4 KT S7 S6 P6 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_6).2).2).2).2
theorem chk6 : ChkL 4 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
private theorem depthChecks_5 : (bD0 4 KT S6 S5 P5 &&
    (bM 4 KT MM.TS MM.K2g S6 S5 P5 &&
    (bM2 4 M2.SQ M2.TJ S6 S5 P5 &&
    (bM1S 4 KT S6 S5 P5 &&
    (bM1D 4 KT S6 S5 P5))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_5 : bD0 4 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_5).1
theorem mm_5 : bM 4 KT MM.TS MM.K2g S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).1
theorem m2_5 : bM2 4 M2.SQ M2.TJ S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).1
theorem m1S_5 : bM1S 4 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).1
theorem m1D_5 : bM1D 4 KT S6 S5 P5 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_5).2).2).2).2
theorem chk5 : ChkL 4 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
private theorem depthChecks_4 : (bD0 4 KT S5 S4 P4 &&
    (bM 4 KT MM.TS MM.K2g S5 S4 P4 &&
    (bM2 4 M2.SQ M2.TJ S5 S4 P4 &&
    (bM1S 4 KT S5 S4 P4 &&
    (bM1D 4 KT S5 S4 P4))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_4 : bD0 4 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_4).1
theorem mm_4 : bM 4 KT MM.TS MM.K2g S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).1
theorem m2_4 : bM2 4 M2.SQ M2.TJ S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).1
theorem m1S_4 : bM1S 4 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).1
theorem m1D_4 : bM1D 4 KT S5 S4 P4 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_4).2).2).2).2
theorem chk4 : ChkL 4 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
private theorem depthChecks_3 : (bD0 4 KT S4 S3 P3 &&
    (bM 4 KT MM.TS MM.K2g S4 S3 P3 &&
    (bM2 4 M2.SQ M2.TJ S4 S3 P3 &&
    (bM1S 4 KT S4 S3 P3 &&
    (bM1D 4 KT S4 S3 P3))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_3 : bD0 4 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_3).1
theorem mm_3 : bM 4 KT MM.TS MM.K2g S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).1
theorem m2_3 : bM2 4 M2.SQ M2.TJ S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).1
theorem m1S_3 : bM1S 4 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).1
theorem m1D_3 : bM1D 4 KT S4 S3 P3 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_3).2).2).2).2
theorem chk3 : ChkL 4 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
private theorem depthChecks_2 : (bD0 4 KT S3 S2 P2 &&
    (bM 4 KT MM.TS MM.K2g S3 S2 P2 &&
    (bM2 4 M2.SQ M2.TJ S3 S2 P2 &&
    (bM1S 4 KT S3 S2 P2 &&
    (bM1D 4 KT S3 S2 P2))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_2 : bD0 4 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_2).1
theorem mm_2 : bM 4 KT MM.TS MM.K2g S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).1
theorem m2_2 : bM2 4 M2.SQ M2.TJ S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).1
theorem m1S_2 : bM1S 4 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).1
theorem m1D_2 : bM1D 4 KT S3 S2 P2 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_2).2).2).2).2
theorem chk2 : ChkL 4 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
private theorem depthChecks_1 : (bD0 4 KT S2 S1 P1 &&
    (bM 4 KT MM.TS MM.K2g S2 S1 P1 &&
    (bM2 4 M2.SQ M2.TJ S2 S1 P1 &&
    (bM1S 4 KT S2 S1 P1 &&
    (bM1D 4 KT S2 S1 P1))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_1 : bD0 4 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_1).1
theorem mm_1 : bM 4 KT MM.TS MM.K2g S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).1
theorem m2_1 : bM2 4 M2.SQ M2.TJ S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).1
theorem m1S_1 : bM1S 4 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).1
theorem m1D_1 : bM1D 4 KT S2 S1 P1 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_1).2).2).2).2
theorem chk1 : ChkL 4 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
private theorem depthChecks_0 : (bD0 4 KT S1 S0 P0 &&
    (bM 4 KT MM.TS MM.K2g S1 S0 P0 &&
    (bM2 4 M2.SQ M2.TJ S1 S0 P0 &&
    (bM1S 4 KT S1 S0 P0 &&
    (bM1D 4 KT S1 S0 P0))))) = true := by
  rw [CwCut.bD0_cut, CwCut.bM_cut, CwCut.bM2_cut, CwCut.bM1S_cut, CwCut.bM1D_cut]
  decide +kernel
theorem d0_0 : bD0 4 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp depthChecks_0).1
theorem mm_0 : bM 4 KT MM.TS MM.K2g S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).1
theorem m2_0 : bM2 4 M2.SQ M2.TJ S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).1
theorem m1S_0 : bM1S 4 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).1
theorem m1D_0 : bM1D 4 KT S1 S0 P0 = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp depthChecks_0).2).2).2).2
theorem chk0 : ChkL 4 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R4
