import ShrincsGolfCandidate.Match.CodeWL27
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.R27
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_8 : bD0 27 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 27 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 27 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 27 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 27 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 27 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 27 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 27 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 27 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 27 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 27 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 27 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 27 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 27 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 27 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 27 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 27 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 27 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
end PDW.R27
