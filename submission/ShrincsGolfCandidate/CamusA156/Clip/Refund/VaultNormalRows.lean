-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Refund.VaultCodes
import ShrincsGolfCandidate.CamusText.MathBlocks

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
noncomputable section
namespace A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Joint

theorem middleRow1000 : packNormal ⟨1,0,0,0⟩ = assemble .middle (Size.dates ⟨1,0,0,0⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1001 : packNormal ⟨1,0,0,1⟩ = assemble .middle (Size.dates ⟨1,0,0,1⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1002 : packNormal ⟨1,0,0,2⟩ = assemble .middle (Size.dates ⟨1,0,0,2⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1003 : packNormal ⟨1,0,0,3⟩ = assemble .middle (Size.dates ⟨1,0,0,3⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1010 : packNormal ⟨1,0,1,0⟩ = assemble .middle (Size.dates ⟨1,0,1,0⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1011 : packNormal ⟨1,0,1,1⟩ = assemble .middle (Size.dates ⟨1,0,1,1⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1012 : packNormal ⟨1,0,1,2⟩ = assemble .middle (Size.dates ⟨1,0,1,2⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1020 : packNormal ⟨1,0,2,0⟩ = assemble .middle (Size.dates ⟨1,0,2,0⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1021 : packNormal ⟨1,0,2,1⟩ = assemble .middle (Size.dates ⟨1,0,2,1⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1030 : packNormal ⟨1,0,3,0⟩ = assemble .middle (Size.dates ⟨1,0,3,0⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1100 : packNormal ⟨1,1,0,0⟩ = assemble .middle (Size.dates ⟨1,1,0,0⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1101 : packNormal ⟨1,1,0,1⟩ = assemble .middle (Size.dates ⟨1,1,0,1⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1102 : packNormal ⟨1,1,0,2⟩ = assemble .middle (Size.dates ⟨1,1,0,2⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1110 : packNormal ⟨1,1,1,0⟩ = assemble .middle (Size.dates ⟨1,1,1,0⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1111 : packNormal ⟨1,1,1,1⟩ = assemble .middle (Size.dates ⟨1,1,1,1⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1120 : packNormal ⟨1,1,2,0⟩ = assemble .middle (Size.dates ⟨1,1,2,0⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1200 : packNormal ⟨1,2,0,0⟩ = assemble .middle (Size.dates ⟨1,2,0,0⟩) := by rw [← fast_ok]; decide +kernel
theorem middleRow1201 : packNormal ⟨1,2,0,1⟩ = assemble .middle (Size.dates ⟨1,2,0,1⟩) := by rw [← fast_ok]; decide +kernel

end A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Joint

