import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedMiddle28

-- 2026-12-19, Kasimir. Paired update 5 at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 38000000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders rearHeaders)
set_option maxRecDepth 30000


def g28_5 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step284 R28_5 half285 28 1 9 7
noncomputable def m28_5 := front 28 step284
noncomputable def n28_5 := back 28 half285

theorem rdom28_5 : m28_5.dominates 0 0 = true := by decide +kernel
theorem raud28_5 : m28_5.shortAudit R28_5 0 g28_5 = true := by decide +kernel

theorem r28_5 : Certified m28_5 true rearHeaders g28_5 half285 (m28_5.listed R28_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m28_5.complete_audit _ _ _ raud28_5) s
  · exact m28_5.fullRapid_ok n28_5 rearHeaders rfl (front_dom rdom28_5) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[4,6,7,8,9,12,15,18,21,24])
    exact (ranged%[4,6,7,8,9,12,15,18,21,24])
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  intro i j
  apply mixed_ok
  fin_cases i <;> fin_cases j <;> decide +kernel

end Invoice.Fast

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders rearHeaders)
set_option maxRecDepth 30000


ribbonCard half285 F28_5 table28_5 step285 28 9 7
noncomputable def z28_5 := front 28 step285
noncomputable def summary28_5 := front 28 table28_5
theorem ribbon28_5 : Ribbon.check n28_5 summary28_5 = true := by decide +kernel
theorem fdom28_5 (s t : Fin 2) : n28_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_28_5_1 : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_28_5_2 : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_28_5_3 : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_28_5_4 : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_28_5_5a : strip 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 7 0 13 = true := by decide +kernel
theorem cf_28_5_5b : strip 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 7 13 22 = true := by decide +kernel
theorem cf_28_5_5 : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 7 8 = true := strip_join (by decide) cf_28_5_5a cf_28_5_5b
theorem cf_28_5_6a : strip 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 8 0 13 = true := by decide +kernel
theorem cf_28_5_6b : strip 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 8 13 21 = true := by decide +kernel
theorem cf_28_5_6 : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 8 9 = true := strip_join (by decide) cf_28_5_6a cf_28_5_6b
theorem cf_28_5_7 : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_28_5_8 : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_28_5_9 : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 22 29 = true := by decide +kernel
theorem firstMix28_5 : n28_5.mixedFirst z28_5 0 0 = true := by decide +kernel
theorem lastMix28_5 : n28_5.mixedLast z28_5 0 0 = true := by decide +kernel

theorem t28_5 : Certified n28_5 false frontHeaders g28_5 step285 (n28_5.listed F28_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n28_5 z28_5 summary28_5 frontHeaders rfl rfl fdom28_5 ribbon28_5 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_28_5_1 cf_28_5_2) cf_28_5_3) cf_28_5_4) cf_28_5_5) cf_28_5_6) cf_28_5_7) cf_28_5_8) cf_28_5_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix28_5 lastMix28_5

theorem paid285 : Earned 28 5 step285 :=
  certified_next paid284 r28_5 t28_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 38000000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders rearHeaders)
set_option maxRecDepth 30000


def g28_6 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step285 R28_6 half286 28 1 9 7
noncomputable def m28_6 := front 28 step285
noncomputable def n28_6 := back 28 half286

theorem rdom28_6 : m28_6.dominates 0 0 = true := by decide +kernel
theorem raud28_6 : m28_6.shortAudit R28_6 0 g28_6 = true := by decide +kernel

theorem r28_6 : Certified m28_6 true rearHeaders g28_6 half286 (m28_6.listed R28_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m28_6.complete_audit _ _ _ raud28_6) s
  · exact m28_6.fullRapid_ok n28_6 rearHeaders rfl (front_dom rdom28_6) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[4,6,7,8,9,12,15,18,21,24])
    exact (ranged%[4,6,7,8,9,12,15,18,21,24])
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  intro i j
  apply mixed_ok
  fin_cases i <;> fin_cases j <;> decide +kernel

end Invoice.Fast

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders rearHeaders)
set_option maxRecDepth 30000


ribbonCard half286 F28_6 table28_6 step286 28 9 7
noncomputable def z28_6 := front 28 step286
noncomputable def summary28_6 := front 28 table28_6
theorem ribbon28_6 : Ribbon.check n28_6 summary28_6 = true := by decide +kernel
theorem fdom28_6 (s t : Fin 2) : n28_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_28_6_1 : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_28_6_2 : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_28_6_3 : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_28_6_4 : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_28_6_5a : strip 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 7 0 13 = true := by decide +kernel
theorem cf_28_6_5b : strip 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 7 13 22 = true := by decide +kernel
theorem cf_28_6_5 : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 7 8 = true := strip_join (by decide) cf_28_6_5a cf_28_6_5b
theorem cf_28_6_6a : strip 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 8 0 13 = true := by decide +kernel
theorem cf_28_6_6b : strip 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 8 13 21 = true := by decide +kernel
theorem cf_28_6_6 : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 8 9 = true := strip_join (by decide) cf_28_6_6a cf_28_6_6b
theorem cf_28_6_7 : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_28_6_8 : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_28_6_9 : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 22 29 = true := by decide +kernel
theorem firstMix28_6 : n28_6.mixedFirst z28_6 0 0 = true := by decide +kernel
theorem lastMix28_6 : n28_6.mixedLast z28_6 0 0 = true := by decide +kernel

theorem t28_6 : Certified n28_6 false frontHeaders g28_6 step286 (n28_6.listed F28_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n28_6 z28_6 summary28_6 frontHeaders rfl rfl fdom28_6 ribbon28_6 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_28_6_1 cf_28_6_2) cf_28_6_3) cf_28_6_4) cf_28_6_5) cf_28_6_6) cf_28_6_7) cf_28_6_8) cf_28_6_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix28_6 lastMix28_6

theorem paid286 : Earned 28 6 step286 :=
  certified_next paid285 r28_6 t28_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step286 single28 joint28 28
noncomputable def batch28 : Book := ⟨single28,joint28⟩

theorem single_ok28 (c : ℕ) (hc : c < 28) :
    checkSingle 28 step286 batch28 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok28 (h : ℕ) (hh : h ≤ depth 28) :
    Draft.checkBlock 28 step286 batch28 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid28 : Valid 28 step286 batch28 :=
  Draft.validBy single_ok28 joint_ok28

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
