-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Repeated

/-! Kernel comparison of the four large independent code fragments. -/
set_option maxRecDepth 160000
set_option maxHeartbeats 12000000
namespace A156.Shrink.Witness
open A156.Sign

theorem firstExact : prior part01 = Root.firstFill := by
  apply eq_of_beq
  decide +kernel

theorem batchExact : prior part03 = Batch.branch (Batch.all 8) := by
  apply eq_of_beq
  decide +kernel

theorem launchExact : prior part05 = Turn.build 0 := by
  apply eq_of_beq
  decide +kernel

theorem sliceExact : prior part11 = Slice.program := by
  apply eq_of_beq
  decide +kernel

end A156.Shrink.Witness
