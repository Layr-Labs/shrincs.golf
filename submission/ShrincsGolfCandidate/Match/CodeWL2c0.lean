import ShrincsGolfCandidate.Match.CodeWL2
/-! Loads 2 to 9, weighted middle code: kernel checks of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.R2
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 2 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 2 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 2 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 2 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 2 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 2 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 2 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 2 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 2 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 2 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 2 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 2 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 2 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 2 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 2 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 2 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 2 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 2 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 2 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 2 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 2 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 2 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 2 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 2 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 2 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 2 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 2 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 2 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 2 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 2 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 2 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 2 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 2 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 2 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 2 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 2 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 2 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 2 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 2 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 2 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 2 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 2 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 2 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 2 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 2 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 2 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 2 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 2 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 2 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 2 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 2 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 2 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 2 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 2 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 2 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 2 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 2 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 2 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 2 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 2 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 2 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 2 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 2 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 2 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 2 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 2 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 2 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 2 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 2 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 2 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 2 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 2 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R2
namespace PDW.R3
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 3 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 3 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 3 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 3 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 3 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 3 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 3 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 3 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 3 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 3 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 3 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 3 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 3 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 3 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 3 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 3 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 3 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 3 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 3 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 3 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 3 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 3 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 3 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 3 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 3 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 3 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 3 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 3 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 3 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 3 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 3 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 3 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 3 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 3 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 3 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 3 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 3 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 3 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 3 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 3 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 3 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 3 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 3 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 3 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 3 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 3 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 3 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 3 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 3 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 3 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 3 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 3 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 3 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 3 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 3 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 3 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 3 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 3 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 3 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 3 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 3 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 3 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 3 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 3 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 3 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 3 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 3 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 3 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 3 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 3 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 3 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 3 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R3
namespace PDW.R4
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 4 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 4 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 4 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 4 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 4 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 4 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 4 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 4 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 4 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 4 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 4 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 4 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 4 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 4 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 4 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 4 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 4 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 4 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 4 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 4 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 4 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 4 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 4 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 4 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 4 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 4 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 4 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 4 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 4 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 4 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 4 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 4 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 4 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 4 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 4 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 4 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 4 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 4 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 4 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 4 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 4 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 4 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 4 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 4 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 4 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 4 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 4 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 4 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 4 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 4 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 4 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 4 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 4 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 4 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 4 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 4 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 4 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 4 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 4 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 4 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 4 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 4 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 4 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 4 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 4 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 4 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 4 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 4 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 4 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 4 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 4 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 4 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R4
namespace PDW.R5
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 5 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 5 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 5 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 5 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 5 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 5 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 5 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 5 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 5 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 5 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 5 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 5 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 5 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 5 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 5 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 5 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 5 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 5 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 5 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 5 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 5 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 5 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 5 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 5 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 5 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 5 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 5 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 5 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 5 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 5 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 5 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 5 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 5 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 5 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 5 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 5 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 5 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 5 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 5 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 5 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 5 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 5 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 5 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 5 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 5 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 5 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 5 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 5 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 5 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 5 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 5 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 5 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 5 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 5 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 5 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 5 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 5 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 5 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 5 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 5 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 5 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 5 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 5 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 5 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 5 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 5 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 5 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 5 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 5 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 5 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 5 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 5 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R5
namespace PDW.R6
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 6 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 6 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 6 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 6 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 6 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 6 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 6 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 6 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 6 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 6 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 6 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 6 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 6 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 6 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 6 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 6 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 6 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 6 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 6 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 6 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 6 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 6 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 6 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 6 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 6 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 6 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 6 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 6 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 6 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 6 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 6 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 6 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 6 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 6 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 6 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 6 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 6 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 6 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 6 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 6 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 6 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 6 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 6 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 6 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 6 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 6 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 6 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 6 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 6 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 6 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 6 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 6 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 6 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 6 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 6 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 6 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 6 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 6 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 6 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 6 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 6 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 6 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 6 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 6 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 6 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 6 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 6 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 6 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 6 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 6 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 6 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 6 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R6
namespace PDW.R7
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 7 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 7 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 7 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 7 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 7 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 7 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 7 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 7 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 7 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 7 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 7 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 7 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 7 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 7 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 7 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 7 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 7 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 7 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 7 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 7 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 7 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 7 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 7 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 7 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 7 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 7 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 7 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 7 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 7 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 7 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 7 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 7 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 7 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 7 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 7 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 7 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 7 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 7 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 7 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 7 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 7 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 7 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 7 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 7 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 7 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 7 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 7 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 7 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 7 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 7 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 7 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 7 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 7 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 7 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 7 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 7 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 7 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 7 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 7 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 7 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 7 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 7 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 7 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 7 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 7 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 7 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 7 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 7 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 7 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 7 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 7 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 7 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R7
namespace PDW.R8
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 8 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 8 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 8 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 8 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 8 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 8 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 8 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 8 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 8 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 8 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 8 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 8 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 8 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 8 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 8 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 8 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 8 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 8 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 8 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 8 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 8 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 8 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 8 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 8 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 8 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 8 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 8 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 8 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 8 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 8 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 8 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 8 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 8 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 8 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 8 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 8 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 8 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 8 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 8 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 8 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 8 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 8 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 8 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 8 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 8 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 8 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 8 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 8 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 8 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 8 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 8 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 8 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 8 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 8 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 8 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 8 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 8 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 8 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 8 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 8 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 8 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 8 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 8 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 8 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 8 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 8 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 8 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 8 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 8 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 8 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 8 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 8 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R8
namespace PDW.R9
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 9 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 9 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 9 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 9 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 9 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 9 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 9 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 9 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 9 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 9 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 9 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 9 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 9 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 9 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 9 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 9 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 9 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 9 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 9 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 9 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 9 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 9 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 9 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 9 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 9 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 9 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 9 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 9 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 9 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 9 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 9 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 9 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 9 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 9 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 9 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 9 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 9 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 9 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 9 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 9 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 9 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 9 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 9 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 9 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 9 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 9 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 9 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 9 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 9 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 9 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 9 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 9 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 9 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 9 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 9 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 9 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 9 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 9 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 9 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 9 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 9 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 9 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 9 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 9 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 9 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 9 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 9 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 9 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 9 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 9 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 9 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 9 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R9
