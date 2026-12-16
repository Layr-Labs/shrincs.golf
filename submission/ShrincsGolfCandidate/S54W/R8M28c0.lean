-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.M28
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R28
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_2 : bD0 28 KT S3 S2 P2 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_2 : bM 28 KT MM.TS MM.K2g S3 S2 P2 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_2 : bM2 28 M2.SQ M2.TJ S3 S2 P2 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_2 : bM1S 28 KT S3 S2 P2 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_2 : bM1D 28 KT S3 S2 P2 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk2 : ChkL 28 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 28 KT S2 S1 P1 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_1 : bM 28 KT MM.TS MM.K2g S2 S1 P1 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_1 : bM2 28 M2.SQ M2.TJ S2 S1 P1 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_1 : bM1S 28 KT S2 S1 P1 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_1 : bM1D 28 KT S2 S1 P1 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk1 : ChkL 28 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 28 KT S1 S0 P0 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_0 : bM 28 KT MM.TS MM.K2g S1 S0 P0 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_0 : bM2 28 M2.SQ M2.TJ S1 S0 P0 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_0 : bM1S 28 KT S1 S0 P0 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_0 : bM1D 28 KT S1 S0 P0 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk0 : ChkL 28 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R28
