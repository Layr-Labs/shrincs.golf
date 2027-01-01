-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Rows.Grid.LateW1Chunk3
import ShrincsGolfCandidate.CamusA156.Rows.Grid.LateW1Row3
import ShrincsGolfCandidate.CamusA156.Rows.Grid.LateW1Row4
import ShrincsGolfCandidate.CamusA156.Rows.Grid.LateW1Row5
import ShrincsGolfCandidate.CamusA156.Rows.Grid.LateW1Row6
import ShrincsGolfCandidate.CamusA156.Rows.Grid.LateW1Row7
import ShrincsGolfCandidate.CamusA156.Rows.Grid.LateW1Row8

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

noncomputable section
namespace A156.RowsClosed.Calendar8.Grid

private def wl1 := mergeWL13 w1_00 w1_01 w1_02 w1_03 w1_04 w1_05 w1_06 w1_07 w1_08 w1_09 w1_10 w1_11 w1_12
private def wl2 := mergeWL6x13 w2_0 w2_1 w2_2 w2_3 w2_4 w2_5

def wideLatePack : Nat :=
  let a01 := mergePack 200 156 wl0 wl1
  let a02 := mergePack 200 312 a01 wl2
  let a03 := mergePack 200 468 a02 wl3
  let a04 := mergePack 200 624 a03 wl4
  let a05 := mergePack 200 780 a04 wl5
  let a06 := mergePack 200 936 a05 wl6
  let a07 := mergePack 200 1092 a06 wl7
  mergePack 200 1248 a07 wl8

theorem wideLatePack_ok : packWideLate = some wideLatePack := by
  have h1 : packWideLateSlice 1 0 78 = some wl1 :=
    packWL_merge13 w1_00_ok w1_01_ok w1_02_ok w1_03_ok w1_04_ok w1_05_ok w1_06_ok w1_07_ok w1_08_ok w1_09_ok w1_10_ok w1_11_ok w1_12_ok
  have h2 : packWideLateSlice 2 0 78 = some wl2 :=
    packWL_merge6x13 w2_0_ok w2_1_ok w2_2_ok w2_3_ok w2_4_ok w2_5_ok
  have hl : ∀ i, (wideLateSlice i 0 78).length = 156 := fun i => wideLateSlice_length i 0 78
  have h01 := packListCheckedFast_append wl0_ok h1 (by rw [hl]; decide) (by rw [hl]; decide) (by rw [List.length_append, hl, hl]; decide)
  rw [hl] at h01
  have h02 := packListCheckedFast_append h01 h2 (by rw [List.length_append, hl, hl]; decide) (by rw [hl]; decide) (by simp [hl])
  rw [List.length_append, hl, hl] at h02
  have h03 := packListCheckedFast_append h02 wl3_ok (by simp [hl]) (by rw [hl]; decide) (by simp [hl])
  simp only [List.length_append, hl] at h03
  have h04 := packListCheckedFast_append h03 wl4_ok (by simp [hl]) (by rw [hl]; decide) (by simp [hl])
  simp only [List.length_append, hl] at h04
  have h05 := packListCheckedFast_append h04 wl5_ok (by simp [hl]) (by rw [hl]; decide) (by simp [hl])
  simp only [List.length_append, hl] at h05
  have h06 := packListCheckedFast_append h05 wl6_ok (by simp [hl]) (by rw [hl]; decide) (by simp [hl])
  simp only [List.length_append, hl] at h06
  have h07 := packListCheckedFast_append h06 wl7_ok (by simp [hl]) (by rw [hl]; decide) (by simp [hl])
  simp only [List.length_append, hl] at h07
  have h08 := packListCheckedFast_append h07 wl8_ok (by simp [hl]) (by rw [hl]; decide) (by simp [hl])
  simp only [List.length_append, hl] at h08
  unfold packWideLate wideLatePack mergePack
  rw [wideLateEntries_eq_slices]
  simpa only [List.append_assoc] using h08

end A156.RowsClosed.Calendar8.Grid
