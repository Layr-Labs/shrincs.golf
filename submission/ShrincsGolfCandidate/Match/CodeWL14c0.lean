import ShrincsGolfCandidate.Match.CodeWL2
/-! Loads 14 to 17, weighted middle code: kernel checks of all rounds. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.R14
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 14 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 14 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 14 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 14 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 14 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 14 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 14 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 14 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 14 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 14 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 14 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 14 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 14 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 14 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 14 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 14 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 14 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 14 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 14 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 14 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 14 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 14 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 14 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 14 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 14 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 14 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 14 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 14 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 14 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 14 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 14 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 14 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 14 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 14 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 14 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 14 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 14 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 14 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 14 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 14 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 14 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 14 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 14 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 14 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 14 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 14 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 14 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 14 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 14 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 14 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 14 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 14 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 14 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 14 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 14 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 14 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 14 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 14 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 14 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 14 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 14 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 14 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 14 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 14 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 14 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 14 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 14 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 14 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 14 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 14 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 14 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 14 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R14
namespace PDW.R15
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 15 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 15 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 15 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 15 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 15 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 15 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 15 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 15 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 15 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 15 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 15 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 15 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 15 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 15 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 15 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 15 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 15 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 15 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 15 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 15 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 15 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 15 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 15 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 15 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 15 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 15 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 15 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 15 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 15 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 15 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 15 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 15 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 15 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 15 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 15 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 15 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 15 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 15 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 15 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 15 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 15 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 15 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 15 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 15 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 15 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 15 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 15 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 15 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 15 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 15 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 15 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 15 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 15 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 15 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 15 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 15 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 15 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 15 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 15 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 15 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 15 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 15 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 15 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 15 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 15 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 15 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 15 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 15 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 15 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 15 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 15 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 15 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R15
namespace PDW.R16
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 16 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 16 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 16 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 16 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 16 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 16 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 16 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 16 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 16 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 16 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 16 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 16 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 16 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 16 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 16 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 16 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 16 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 16 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 16 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 16 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 16 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 16 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 16 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 16 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 16 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 16 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 16 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 16 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 16 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 16 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 16 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 16 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 16 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 16 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 16 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 16 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 16 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 16 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 16 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 16 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 16 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 16 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 16 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 16 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 16 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 16 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 16 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 16 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 16 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 16 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 16 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 16 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 16 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 16 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 16 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 16 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 16 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 16 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 16 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 16 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 16 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 16 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 16 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 16 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 16 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 16 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 16 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 16 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 16 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 16 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 16 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 16 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R16
namespace PDW.R17
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 17 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 17 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 17 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 17 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 17 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 17 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 17 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 17 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 17 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 17 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 17 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 17 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 17 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 17 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 17 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 17 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 17 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 17 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 17 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 17 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 17 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 17 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 17 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 17 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 17 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 17 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 17 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 17 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 17 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 17 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 17 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 17 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 17 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 17 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 17 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 17 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 17 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 17 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 17 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 17 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 17 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 17 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 17 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 17 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 17 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 17 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 17 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 17 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 17 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 17 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 17 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 17 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 17 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 17 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 17 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 17 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 17 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 17 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 17 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 17 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 17 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 17 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 17 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 17 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 17 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 17 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 17 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 17 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 17 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 17 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 17 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 17 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R17
