import ShrincsGolfCandidate.Match.CodeWL25
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.R25
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_7 : bD0 25 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 25 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 25 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 25 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 25 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 25 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 25 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 25 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 25 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 25 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 25 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 25 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
theorem d0_5 : bD0 25 KT S6 S5 P5 = true := by decide +kernel
theorem mm_5 : bM 25 KT MM.TS MM.K2g S6 S5 P5 = true := by decide +kernel
theorem m2_5 : bM2 25 M2.SQ M2.TJ S6 S5 P5 = true := by decide +kernel
theorem m1S_5 : bM1S 25 KT S6 S5 P5 = true := by decide +kernel
theorem m1D_5 : bM1D 25 KT S6 S5 P5 = true := by decide +kernel
theorem chk5 : ChkL 25 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 25 KT S5 S4 P4 = true := by decide +kernel
theorem mm_4 : bM 25 KT MM.TS MM.K2g S5 S4 P4 = true := by decide +kernel
theorem m2_4 : bM2 25 M2.SQ M2.TJ S5 S4 P4 = true := by decide +kernel
theorem m1S_4 : bM1S 25 KT S5 S4 P4 = true := by decide +kernel
theorem m1D_4 : bM1D 25 KT S5 S4 P4 = true := by decide +kernel
theorem chk4 : ChkL 25 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
end PDW.R25
