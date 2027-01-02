-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Refund.Payout
import ShrincsGolfCandidate.CamusA156.Clip.Refund.Floor07

set_option autoImplicit false
set_option maxRecDepth 55000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable section
namespace A156.ClipClosed.Refunds.Duplex.Counters

namespace Floor07

private theorem columns :
    checkColumn 7 curve16 refund16 (tick 16 7 4 (unpackLow cash4) 4) 1 = true ∧
    checkColumn 7 curve16 refund16 (tick 16 7 4 (unpackLow cash4) 4) 2 = true ∧
    checkColumn 7 curve16 refund16 (tick 16 7 4 (unpackLow cash4) 4) 3 = true ∧
    checkColumn 7 curve32 refund32 (tick 32 7 4 (unpackLow cash4) 4) 1 = true ∧
    checkColumn 7 curve32 refund32 (tick 32 7 4 (unpackLow cash4) 4) 2 = true ∧
    checkColumn 7 curve32 refund32 (tick 32 7 4 (unpackLow cash4) 4) 3 = true := by decide +kernel

theorem c16_1 : checkColumn 7 curve16 refund16 (tick 16 7 4 (unpackLow cash4) 4) 1 = true :=
  columns.1

theorem c16_2 : checkColumn 7 curve16 refund16 (tick 16 7 4 (unpackLow cash4) 4) 2 = true :=
  columns.2.1

theorem c16_3 : checkColumn 7 curve16 refund16 (tick 16 7 4 (unpackLow cash4) 4) 3 = true :=
  columns.2.2.1

theorem c32_1 : checkColumn 7 curve32 refund32 (tick 32 7 4 (unpackLow cash4) 4) 1 = true :=
  columns.2.2.2.1

theorem c32_2 : checkColumn 7 curve32 refund32 (tick 32 7 4 (unpackLow cash4) 4) 2 = true :=
  columns.2.2.2.2.1

theorem c32_3 : checkColumn 7 curve32 refund32 (tick 32 7 4 (unpackLow cash4) 4) 3 = true :=
  columns.2.2.2.2.2

theorem accepted16 : Agrees 16 7 curve16 refund16 :=
  byColumn (exact_at (by decide)) c16_1 c16_2 c16_3

theorem accepted32 : Agrees 32 7 curve32 refund32 :=
  byColumn (exact_at (by decide)) c32_1 c32_2 c32_3

end Floor07

end A156.ClipClosed.Refunds.Duplex.Counters

