-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Refund.VaultNormalRows
import ShrincsGolfCandidate.CamusText.MathBlocks

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0
noncomputable section
namespace A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Joint

private theorem okNormal1210 : packNormal ⟨1,2,1,0⟩ = assemble .middle (Size.dates ⟨1,2,1,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal1300 : packNormal ⟨1,3,0,0⟩ = assemble .middle (Size.dates ⟨1,3,0,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2000 : packNormal ⟨2,0,0,0⟩ = assemble .middle (Size.dates ⟨2,0,0,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2001 : packNormal ⟨2,0,0,1⟩ = assemble .middle (Size.dates ⟨2,0,0,1⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2002 : packNormal ⟨2,0,0,2⟩ = assemble .middle (Size.dates ⟨2,0,0,2⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2010 : packNormal ⟨2,0,1,0⟩ = assemble .middle (Size.dates ⟨2,0,1,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2011 : packNormal ⟨2,0,1,1⟩ = assemble .middle (Size.dates ⟨2,0,1,1⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2020 : packNormal ⟨2,0,2,0⟩ = assemble .middle (Size.dates ⟨2,0,2,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2100 : packNormal ⟨2,1,0,0⟩ = assemble .middle (Size.dates ⟨2,1,0,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2101 : packNormal ⟨2,1,0,1⟩ = assemble .middle (Size.dates ⟨2,1,0,1⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2110 : packNormal ⟨2,1,1,0⟩ = assemble .middle (Size.dates ⟨2,1,1,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal2200 : packNormal ⟨2,2,0,0⟩ = assemble .middle (Size.dates ⟨2,2,0,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal3000 : packNormal ⟨3,0,0,0⟩ = assemble .middle (Size.dates ⟨3,0,0,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal3001 : packNormal ⟨3,0,0,1⟩ = assemble .middle (Size.dates ⟨3,0,0,1⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal3010 : packNormal ⟨3,0,1,0⟩ = assemble .middle (Size.dates ⟨3,0,1,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal3100 : packNormal ⟨3,1,0,0⟩ = assemble .middle (Size.dates ⟨3,1,0,0⟩) := by rw [← fast_ok]; decide +kernel
private theorem okNormal4000 : packNormal ⟨4,0,0,0⟩ = assemble .middle (Size.dates ⟨4,0,0,0⟩) := by rw [← fast_ok]; decide +kernel

theorem packNormal_ok (s : Size) (hn : 0 < s.n) (hs : s.width ≤ 4) :
    packNormal s = assemble .middle s.dates := by
  rcases s with ⟨n,a,b,c⟩
  simp only [Size.width] at hn hs
  have he : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases he with rfl | rfl | rfl | rfl
  · have he : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases he with rfl | rfl | rfl | rfl
    · have he : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases he with rfl | rfl | rfl | rfl
      · have he : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
        rcases he with rfl | rfl | rfl | rfl
        · exact middleRow1000
        · exact middleRow1001
        · exact middleRow1002
        · exact middleRow1003
      · have he : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases he with rfl | rfl | rfl
        · exact middleRow1010
        · exact middleRow1011
        · exact middleRow1012
      · have he : c = 0 ∨ c = 1 := by omega
        rcases he with rfl | rfl
        · exact middleRow1020
        · exact middleRow1021
      · have he : c = 0 := by omega
        subst c
        exact middleRow1030
    · have he : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases he with rfl | rfl | rfl
      · have he : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases he with rfl | rfl | rfl
        · exact middleRow1100
        · exact middleRow1101
        · exact middleRow1102
      · have he : c = 0 ∨ c = 1 := by omega
        rcases he with rfl | rfl
        · exact middleRow1110
        · exact middleRow1111
      · have he : c = 0 := by omega
        subst c
        exact middleRow1120
    · have he : b = 0 ∨ b = 1 := by omega
      rcases he with rfl | rfl
      · have he : c = 0 ∨ c = 1 := by omega
        rcases he with rfl | rfl
        · exact middleRow1200
        · exact middleRow1201
      · have he : c = 0 := by omega
        subst c
        exact okNormal1210
    · have he : b = 0 := by omega
      subst b
      have he : c = 0 := by omega
      subst c
      exact okNormal1300
  · have he : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases he with rfl | rfl | rfl
    · have he : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases he with rfl | rfl | rfl
      · have he : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases he with rfl | rfl | rfl
        · exact okNormal2000
        · exact okNormal2001
        · exact okNormal2002
      · have he : c = 0 ∨ c = 1 := by omega
        rcases he with rfl | rfl
        · exact okNormal2010
        · exact okNormal2011
      · have he : c = 0 := by omega
        subst c
        exact okNormal2020
    · have he : b = 0 ∨ b = 1 := by omega
      rcases he with rfl | rfl
      · have he : c = 0 ∨ c = 1 := by omega
        rcases he with rfl | rfl
        · exact okNormal2100
        · exact okNormal2101
      · have he : c = 0 := by omega
        subst c
        exact okNormal2110
    · have he : b = 0 := by omega
      subst b
      have he : c = 0 := by omega
      subst c
      exact okNormal2200
  · have he : a = 0 ∨ a = 1 := by omega
    rcases he with rfl | rfl
    · have he : b = 0 ∨ b = 1 := by omega
      rcases he with rfl | rfl
      · have he : c = 0 ∨ c = 1 := by omega
        rcases he with rfl | rfl
        · exact okNormal3000
        · exact okNormal3001
      · have he : c = 0 := by omega
        subst c
        exact okNormal3010
    · have he : b = 0 := by omega
      subst b
      have he : c = 0 := by omega
      subst c
      exact okNormal3100
  · have he : a = 0 := by omega
    subst a
    have he : b = 0 := by omega
    subst b
    have he : c = 0 := by omega
    subst c
    exact okNormal4000

end A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Joint

