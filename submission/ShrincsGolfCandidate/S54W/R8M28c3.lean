-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CwCutCore
import ShrincsGolfCandidate.S54W.M28
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PDW.A91R28
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_11 : bD0 28 KT S12 S11 P11 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_11 : bM 28 KT MM.TS MM.K2g S12 S11 P11 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_11 : bM2 28 M2.SQ M2.TJ S12 S11 P11 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_11 : bM1S 28 KT S12 S11 P11 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_11 : bM1D 28 KT S12 S11 P11 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk11 : ChkL 28 S12 S11 P11 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_11, mm_11, m2_11, m1S_11, m1D_11⟩
theorem d0_10 : bD0 28 KT S11 S10 P10 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_10 : bM 28 KT MM.TS MM.K2g S11 S10 P10 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_10 : bM2 28 M2.SQ M2.TJ S11 S10 P10 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_10 : bM1S 28 KT S11 S10 P10 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_10 : bM1D 28 KT S11 S10 P10 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk10 : ChkL 28 S11 S10 P10 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_10, mm_10, m2_10, m1S_10, m1D_10⟩
theorem d0_9 : bD0 28 KT S10 S9 P9 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_9 : bM 28 KT MM.TS MM.K2g S10 S9 P9 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_9 : bM2 28 M2.SQ M2.TJ S10 S9 P9 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_9 : bM1S 28 KT S10 S9 P9 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_9 : bM1D 28 KT S10 S9 P9 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk9 : ChkL 28 S10 S9 P9 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_9, mm_9, m2_9, m1S_9, m1D_9⟩
end PDW.A91R28
