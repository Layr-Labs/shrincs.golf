import ShrincsGolfCandidate.Match.CodeWL25
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.R25
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 25 KT S12 S11 P11 = true := by decide +kernel
theorem mm_11 : bM 25 KT MM.TS MM.K2g S12 S11 P11 = true := by decide +kernel
theorem m2_11 : bM2 25 M2.SQ M2.TJ S12 S11 P11 = true := by decide +kernel
theorem m1S_11 : bM1S 25 KT S12 S11 P11 = true := by decide +kernel
theorem m1D_11 : bM1D 25 KT S12 S11 P11 = true := by decide +kernel
theorem chk11 : ChkL 25 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 25 KT S11 S10 P10 = true := by decide +kernel
theorem mm_10 : bM 25 KT MM.TS MM.K2g S11 S10 P10 = true := by decide +kernel
theorem m2_10 : bM2 25 M2.SQ M2.TJ S11 S10 P10 = true := by decide +kernel
theorem m1S_10 : bM1S 25 KT S11 S10 P10 = true := by decide +kernel
theorem m1D_10 : bM1D 25 KT S11 S10 P10 = true := by decide +kernel
theorem chk10 : ChkL 25 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 25 KT S10 S9 P9 = true := by decide +kernel
theorem mm_9 : bM 25 KT MM.TS MM.K2g S10 S9 P9 = true := by decide +kernel
theorem m2_9 : bM2 25 M2.SQ M2.TJ S10 S9 P9 = true := by decide +kernel
theorem m1S_9 : bM1S 25 KT S10 S9 P9 = true := by decide +kernel
theorem m1D_9 : bM1D 25 KT S10 S9 P9 = true := by decide +kernel
theorem chk9 : ChkL 25 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
theorem d0_8 : bD0 25 KT S9 S8 P8 = true := by decide +kernel
theorem mm_8 : bM 25 KT MM.TS MM.K2g S9 S8 P8 = true := by decide +kernel
theorem m2_8 : bM2 25 M2.SQ M2.TJ S9 S8 P8 = true := by decide +kernel
theorem m1S_8 : bM1S 25 KT S9 S8 P8 = true := by decide +kernel
theorem m1D_8 : bM1D 25 KT S9 S8 P8 = true := by decide +kernel
theorem chk8 : ChkL 25 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
end PDW.R25
