-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.States19
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace PDW.A91R19
open PWS (ChkL)
open P512S (bD0 bM bM2 bM1S bM1D)
theorem d0_5 : bD0 19 KT S6 S5 P5 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_5 : bM 19 KT MM.TS MM.K2g S6 S5 P5 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_5 : bM2 19 M2.SQ M2.TJ S6 S5 P5 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_5 : bM1S 19 KT S6 S5 P5 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_5 : bM1D 19 KT S6 S5 P5 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk5 : ChkL 19 S6 S5 P5 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_5, mm_5, m2_5, m1S_5, m1D_5⟩
theorem d0_4 : bD0 19 KT S5 S4 P4 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_4 : bM 19 KT MM.TS MM.K2g S5 S4 P4 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_4 : bM2 19 M2.SQ M2.TJ S5 S4 P4 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_4 : bM1S 19 KT S5 S4 P4 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_4 : bM1D 19 KT S5 S4 P4 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk4 : ChkL 19 S5 S4 P4 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_4, mm_4, m2_4, m1S_4, m1D_4⟩
theorem d0_3 : bD0 19 KT S4 S3 P3 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_3 : bM 19 KT MM.TS MM.K2g S4 S3 P3 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_3 : bM2 19 M2.SQ M2.TJ S4 S3 P3 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_3 : bM1S 19 KT S4 S3 P3 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_3 : bM1D 19 KT S4 S3 P3 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk3 : ChkL 19 S4 S3 P3 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_3, mm_3, m2_3, m1S_3, m1D_3⟩
theorem d0_2 : bD0 19 KT S3 S2 P2 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_2 : bM 19 KT MM.TS MM.K2g S3 S2 P2 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_2 : bM2 19 M2.SQ M2.TJ S3 S2 P2 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_2 : bM1S 19 KT S3 S2 P2 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_2 : bM1D 19 KT S3 S2 P2 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk2 : ChkL 19 S3 S2 P2 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_2, mm_2, m2_2, m1S_2, m1D_2⟩
theorem d0_1 : bD0 19 KT S2 S1 P1 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_1 : bM 19 KT MM.TS MM.K2g S2 S1 P1 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_1 : bM2 19 M2.SQ M2.TJ S2 S1 P1 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_1 : bM1S 19 KT S2 S1 P1 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_1 : bM1D 19 KT S2 S1 P1 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk1 : ChkL 19 S2 S1 P1 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_1, mm_1, m2_1, m1S_1, m1D_1⟩
theorem d0_0 : bD0 19 KT S1 S0 P0 = true := by
  rw [CwCut.bD0_cut]
  decide +kernel
theorem mm_0 : bM 19 KT MM.TS MM.K2g S1 S0 P0 = true := by
  rw [CwCut.bM_cut]
  decide +kernel
theorem m2_0 : bM2 19 M2.SQ M2.TJ S1 S0 P0 = true := by
  rw [CwCut.bM2_cut]
  decide +kernel
theorem m1S_0 : bM1S 19 KT S1 S0 P0 = true := by
  rw [CwCut.bM1S_cut]
  decide +kernel
theorem m1D_0 : bM1D 19 KT S1 S0 P0 = true := by
  rw [CwCut.bM1D_cut]
  decide +kernel
theorem chk0 : ChkL 19 S1 S0 P0 := ⟨⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, d0_0, mm_0, m2_0, m1S_0, m1D_0⟩
end PDW.A91R19
