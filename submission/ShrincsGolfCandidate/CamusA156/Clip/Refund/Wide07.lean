-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Refund.Join
import ShrincsGolfCandidate.CamusA156.Clip.Refund.Pages

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false
noncomputable section
namespace A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Dense

def fullPage7 : Archive := A156.ClipClosed.Refunds.Duplex.Counters.fullPage7

def tailPage7 : Archive := A156.ClipClosed.Refunds.Duplex.Counters.tailPage7

private theorem part7_0_0 : checkPart 7 0 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_0_4 : checkPart 7 0 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_0 : checked 7 0 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 0 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 0 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_0_0 part7_0_4)
private theorem part7_1_0 : checkPart 7 1 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_1_4 : checkPart 7 1 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_1 : checked 7 1 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 1 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 1 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_1_0 part7_1_4)
private theorem part7_2_0 : checkPart 7 2 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_2_4 : checkPart 7 2 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_2 : checked 7 2 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 2 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 2 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_2_0 part7_2_4)
private theorem part7_3_0 : checkPart 7 3 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_3_4 : checkPart 7 3 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_3 : checked 7 3 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 3 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 3 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_3_0 part7_3_4)
private theorem part7_4_0 : checkPart 7 4 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_4_4 : checkPart 7 4 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_4 : checked 7 4 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 4 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 4 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_4_0 part7_4_4)
private theorem part7_5_0 : checkPart 7 5 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_5_4 : checkPart 7 5 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_5 : checked 7 5 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 5 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 5 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_5_0 part7_5_4)
private theorem part7_6_0 : checkPart 7 6 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_6_4 : checkPart 7 6 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_6 : checked 7 6 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 6 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 6 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_6_0 part7_6_4)
private theorem part7_7_0 : checkPart 7 7 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_7_4 : checkPart 7 7 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_7 : checked 7 7 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 7 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 7 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_7_0 part7_7_4)
private theorem part7_8_0 : checkPart 7 8 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_8_4 : checkPart 7 8 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_8 : checked 7 8 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 8 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 8 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_8_0 part7_8_4)
private theorem part7_9_0 : checkPart 7 9 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_9_4 : checkPart 7 9 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_9 : checked 7 9 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 9 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 9 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_9_0 part7_9_4)
private theorem part7_10_0 : checkPart 7 10 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_10_4 : checkPart 7 10 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_10 : checked 7 10 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 10 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 10 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_10_0 part7_10_4)
private theorem part7_11_0 : checkPart 7 11 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_11_4 : checkPart 7 11 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_11 : checked 7 11 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 11 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 11 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_11_0 part7_11_4)
private theorem part7_12_0 : checkPart 7 12 (vaultAt fullPage7) (fetchAt tailPage7) 0 4 = true := by decide +kernel
private theorem part7_12_4 : checkPart 7 12 (vaultAt fullPage7) (fetchAt tailPage7) 4 4 = true := by decide +kernel
private theorem ok7_12 : checked 7 12 (vaultAt fullPage7) (fetchAt tailPage7) = true := @joinStart 7 12 (vaultAt fullPage7) (fetchAt tailPage7) (@joined 7 12 0 4 4 (vaultAt fullPage7) (fetchAt tailPage7) part7_12_0 part7_12_4)

theorem envelope7 : Envelope 7 (prices (vaultAt fullPage7)) (prices (fetchAt tailPage7)) := by
  apply envelope_ok
  intro t ht
  have hs : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok7_0
  · exact ok7_1
  · exact ok7_2
  · exact ok7_3
  · exact ok7_4
  · exact ok7_5
  · exact ok7_6
  · exact ok7_7
  · exact ok7_8
  · exact ok7_9
  · exact ok7_10
  · exact ok7_11
  · exact ok7_12

end A156.ClipClosed.Refunds.Duplex.Playback.Catalogue.Profiles.Dense
