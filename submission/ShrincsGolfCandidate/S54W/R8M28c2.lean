-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.M28
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R28
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_8 : bD0 28 KT S9 S8 P8 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_8 : bM 28 KT MM.TS MM.K2g S9 S8 P8 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_8 : bM2 28 M2.SQ M2.TJ S9 S8 P8 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_8 : bM1S 28 KT S9 S8 P8 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_8 : bM1D 28 KT S9 S8 P8 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk8 : ChkL 28 S9 S8 P8 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_8, mm_8, m2_8, m1S_8, m1D_8⟩
theorem d0_7 : bD0 28 KT S8 S7 P7 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_7 : bM 28 KT MM.TS MM.K2g S8 S7 P7 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_7 : bM2 28 M2.SQ M2.TJ S8 S7 P7 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_7 : bM1S 28 KT S8 S7 P7 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_7 : bM1D 28 KT S8 S7 P7 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk7 : ChkL 28 S8 S7 P7 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_7, mm_7, m2_7, m1S_7, m1D_7⟩
theorem d0_6 : bD0 28 KT S7 S6 P6 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_6 : bM 28 KT MM.TS MM.K2g S7 S6 P6 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_6 : bM2 28 M2.SQ M2.TJ S7 S6 P6 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_6 : bM1S 28 KT S7 S6 P6 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_6 : bM1D 28 KT S7 S6 P6 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk6 : ChkL 28 S7 S6 P6 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_6, mm_6, m2_6, m1S_6, m1D_6⟩
end PDW.A91R28
