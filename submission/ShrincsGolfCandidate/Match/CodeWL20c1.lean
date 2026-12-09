import ShrincsGolfCandidate.Match.CodeWL20
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.R20
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 20 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 20 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 20 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 20 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 20 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 20 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 20 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 20 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 20 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 20 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 20 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 20 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 20 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 20 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 20 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 20 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 20 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 20 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 20 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 20 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 20 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 20 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 20 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 20 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 20 KT S8 S7 P7 = true := by decide +kernel
theorem mm_7 : bM 20 KT MM.TS MM.K2g S8 S7 P7 = true := by decide +kernel
theorem m2_7 : bM2 20 M2.SQ M2.TJ S8 S7 P7 = true := by decide +kernel
theorem m1S_7 : bM1S 20 KT S8 S7 P7 = true := by decide +kernel
theorem m1D_7 : bM1D 20 KT S8 S7 P7 = true := by decide +kernel
theorem chk7 : ChkL 20 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 20 KT S7 S6 P6 = true := by decide +kernel
theorem mm_6 : bM 20 KT MM.TS MM.K2g S7 S6 P6 = true := by decide +kernel
theorem m2_6 : bM2 20 M2.SQ M2.TJ S7 S6 P6 = true := by decide +kernel
theorem m1S_6 : bM1S 20 KT S7 S6 P6 = true := by decide +kernel
theorem m1D_6 : bM1D 20 KT S7 S6 P6 = true := by decide +kernel
theorem chk6 : ChkL 20 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
end PDW.R20
