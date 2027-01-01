-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Distinct
import ShrincsGolfCandidate.CamusA156.Compact.Spine

/-! Match the small remaining fragments and compose the complete source identity. -/
set_option autoImplicit false
set_option maxRecDepth 160000
set_option maxHeartbeats 12000000
namespace A156.Shrink.Witness
open A156.Sign

theorem splitPage (n : Nat) (l r : Page) :
    prior (.split n l r) = prior l ++ prior r := by
  simp only [prior, Page.lines, List.flatMap_append]

theorem eq00 : prior part00 = chunk00 := by
  apply eq_of_beq
  decide +kernel

theorem eq02 : prior part02 = chunk02 := by
  apply eq_of_beq
  decide +kernel

theorem eq04 : prior part04 = chunk04 := by
  apply eq_of_beq
  decide +kernel

theorem eq06 : prior part06 = chunk06 := by
  apply eq_of_beq
  decide +kernel

theorem eq08 : prior part08 = chunk08 := by
  apply eq_of_beq
  decide +kernel

theorem eq10 : prior part10 = chunk10 := by
  apply eq_of_beq
  decide +kernel

theorem eq12 : prior part12 = chunk12 := by
  apply eq_of_beq
  decide +kernel

theorem identical : bundle.oldCode = Boot.allCode Close.task := by
  rw [← reference_eq]
  change program (prior caller.tree) = program reference
  apply congrArg program
  simp only [caller, splitPage, repeatedFirst, repeatedBody, eq00, eq02, eq04, eq06,
    eq08, eq10, eq12, reference, chunk01, chunk03, chunk05, chunk11, firstExact,
    batchExact, launchExact, sliceExact, List.append_assoc]

end A156.Shrink.Witness
