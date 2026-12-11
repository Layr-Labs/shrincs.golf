import ShrincsGolfCandidate.Match.CodeWL26
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.R26
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_3 : bD0 26 KT S4 S3 P3 = true := by decide +kernel
theorem mm_3 : bM 26 KT MM.TS MM.K2g S4 S3 P3 = true := by decide +kernel
theorem m2_3 : bM2 26 M2.SQ M2.TJ S4 S3 P3 = true := by decide +kernel
theorem m1S_3 : bM1S 26 KT S4 S3 P3 = true := by decide +kernel
theorem m1D_3 : bM1D 26 KT S4 S3 P3 = true := by decide +kernel
theorem chk3 : ChkL 26 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 26 KT S3 S2 P2 = true := by decide +kernel
theorem mm_2 : bM 26 KT MM.TS MM.K2g S3 S2 P2 = true := by decide +kernel
theorem m2_2 : bM2 26 M2.SQ M2.TJ S3 S2 P2 = true := by decide +kernel
theorem m1S_2 : bM1S 26 KT S3 S2 P2 = true := by decide +kernel
theorem m1D_2 : bM1D 26 KT S3 S2 P2 = true := by decide +kernel
theorem chk2 : ChkL 26 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 26 KT S2 S1 P1 = true := by decide +kernel
theorem mm_1 : bM 26 KT MM.TS MM.K2g S2 S1 P1 = true := by decide +kernel
theorem m2_1 : bM2 26 M2.SQ M2.TJ S2 S1 P1 = true := by decide +kernel
theorem m1S_1 : bM1S 26 KT S2 S1 P1 = true := by decide +kernel
theorem m1D_1 : bM1D 26 KT S2 S1 P1 = true := by decide +kernel
theorem chk1 : ChkL 26 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 26 KT S1 S0 P0 = true := by decide +kernel
theorem mm_0 : bM 26 KT MM.TS MM.K2g S1 S0 P0 = true := by decide +kernel
theorem m2_0 : bM2 26 M2.SQ M2.TJ S1 S0 P0 = true := by decide +kernel
theorem m1S_0 : bM1S 26 KT S1 S0 P0 = true := by decide +kernel
theorem m1D_0 : bM1D 26 KT S1 S0 P0 = true := by decide +kernel
theorem chk0 : ChkL 26 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.R26
