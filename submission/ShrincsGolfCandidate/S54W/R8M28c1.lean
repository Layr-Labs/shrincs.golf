-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.M28
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R28
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_5 : bD0 28 KT S6 S5 P5 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_5 : bM 28 KT MM.TS MM.K2g S6 S5 P5 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_5 : bM2 28 M2.SQ M2.TJ S6 S5 P5 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_5 : bM1S 28 KT S6 S5 P5 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_5 : bM1D 28 KT S6 S5 P5 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk5 : ChkL 28 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 28 KT S5 S4 P4 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_4 : bM 28 KT MM.TS MM.K2g S5 S4 P4 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_4 : bM2 28 M2.SQ M2.TJ S5 S4 P4 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_4 : bM1S 28 KT S5 S4 P4 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_4 : bM1D 28 KT S5 S4 P4 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk4 : ChkL 28 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 28 KT S4 S3 P3 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_3 : bM 28 KT MM.TS MM.K2g S4 S3 P3 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_3 : bM2 28 M2.SQ M2.TJ S4 S3 P3 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_3 : bM1S 28 KT S4 S3 P3 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_3 : bM1D 28 KT S4 S3 P3 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk3 : ChkL 28 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
end PDW.A91R28
