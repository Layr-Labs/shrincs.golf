import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 2 at load 27.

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


def g27_2 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step281 R27_2 half272 27 1 9 7
noncomputable def m27_2 := front 27 step281
noncomputable def n27_2 := back 27 half272

theorem rdom27_2 : m27_2.dominates 0 0 = true := by decide +kernel
theorem raud27_2 : m27_2.shortAudit R27_2 0 g27_2 = true := by decide +kernel

theorem r27_2 : Certified m27_2 true rearHeaders g27_2 half272 (m27_2.listed R27_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m27_2.complete_audit _ _ _ raud27_2) s
  · exact m27_2.fullRapid_ok n27_2 rearHeaders rfl (front_dom rdom27_2) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half272 F27_2 table27_2 step272 27 9 7
noncomputable def z27_2 := front 27 step272
noncomputable def summary27_2 := front 27 table27_2
theorem ribbon27_2 : Ribbon.check n27_2 summary27_2 = true := by decide +kernel
theorem fdom27_2 (s t : Fin 2) : n27_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_27_2_1 : part 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_27_2_2 : part 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_27_2_3 : part 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_27_2_4 : part 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_27_2_5a : strip 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 7 0 13 = true := by decide +kernel
theorem cf_27_2_5b : strip 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 7 13 21 = true := by decide +kernel
theorem cf_27_2_5 : part 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 7 8 = true := strip_join (by decide) cf_27_2_5a cf_27_2_5b
theorem cf_27_2_6a : strip 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 8 0 12 = true := by decide +kernel
theorem cf_27_2_6b : strip 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 8 12 20 = true := by decide +kernel
theorem cf_27_2_6 : part 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 8 9 = true := strip_join (by decide) cf_27_2_6a cf_27_2_6b
theorem cf_27_2_7 : part 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_27_2_8 : part 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_27_2_9 : part 27 false (Ribbon.bill n27_2 z27_2 summary27_2 frontHeaders) 22 28 = true := by decide +kernel
theorem firstMix27_2 : n27_2.mixedFirst z27_2 0 0 = true := by decide +kernel
theorem lastMix27_2 : n27_2.mixedLast z27_2 0 0 = true := by decide +kernel

theorem t27_2 : Certified n27_2 false frontHeaders g27_2 step272 (n27_2.listed F27_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n27_2 z27_2 summary27_2 frontHeaders rfl rfl fdom27_2 ribbon27_2 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_27_2_1 cf_27_2_2) cf_27_2_3) cf_27_2_4) cf_27_2_5) cf_27_2_6) cf_27_2_7) cf_27_2_8) cf_27_2_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix27_2 lastMix27_2

theorem paid272 : Earned 27 2 step272 :=
  certified_next (first_at 27 (by decide)) r27_2 t27_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 27.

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


def g27_3 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step272 R27_3 half273 27 1 9 7
noncomputable def m27_3 := front 27 step272
noncomputable def n27_3 := back 27 half273

theorem rdom27_3 : m27_3.dominates 0 0 = true := by decide +kernel
theorem raud27_3 : m27_3.shortAudit R27_3 0 g27_3 = true := by decide +kernel

theorem r27_3 : Certified m27_3 true rearHeaders g27_3 half273 (m27_3.listed R27_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m27_3.complete_audit _ _ _ raud27_3) s
  · exact m27_3.fullRapid_ok n27_3 rearHeaders rfl (front_dom rdom27_3) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half273 F27_3 table27_3 step273 27 9 7
noncomputable def z27_3 := front 27 step273
noncomputable def summary27_3 := front 27 table27_3
theorem ribbon27_3 : Ribbon.check n27_3 summary27_3 = true := by decide +kernel
theorem fdom27_3 (s t : Fin 2) : n27_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_27_3_1 : part 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_27_3_2 : part 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_27_3_3 : part 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_27_3_4 : part 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_27_3_5a : strip 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 7 0 13 = true := by decide +kernel
theorem cf_27_3_5b : strip 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 7 13 21 = true := by decide +kernel
theorem cf_27_3_5 : part 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 7 8 = true := strip_join (by decide) cf_27_3_5a cf_27_3_5b
theorem cf_27_3_6a : strip 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 8 0 12 = true := by decide +kernel
theorem cf_27_3_6b : strip 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 8 12 20 = true := by decide +kernel
theorem cf_27_3_6 : part 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 8 9 = true := strip_join (by decide) cf_27_3_6a cf_27_3_6b
theorem cf_27_3_7 : part 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_27_3_8 : part 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_27_3_9 : part 27 false (Ribbon.bill n27_3 z27_3 summary27_3 frontHeaders) 22 28 = true := by decide +kernel
theorem firstMix27_3 : n27_3.mixedFirst z27_3 0 0 = true := by decide +kernel
theorem lastMix27_3 : n27_3.mixedLast z27_3 0 0 = true := by decide +kernel

theorem t27_3 : Certified n27_3 false frontHeaders g27_3 step273 (n27_3.listed F27_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n27_3 z27_3 summary27_3 frontHeaders rfl rfl fdom27_3 ribbon27_3 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_27_3_1 cf_27_3_2) cf_27_3_3) cf_27_3_4) cf_27_3_5) cf_27_3_6) cf_27_3_7) cf_27_3_8) cf_27_3_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix27_3 lastMix27_3

theorem paid273 : Earned 27 3 step273 :=
  certified_next paid272 r27_3 t27_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 27.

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


def g27_4 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step273 R27_4 half274 27 1 9 7
noncomputable def m27_4 := front 27 step273
noncomputable def n27_4 := back 27 half274

theorem rdom27_4 : m27_4.dominates 0 0 = true := by decide +kernel
theorem raud27_4 : m27_4.shortAudit R27_4 0 g27_4 = true := by decide +kernel

theorem r27_4 : Certified m27_4 true rearHeaders g27_4 half274 (m27_4.listed R27_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m27_4.complete_audit _ _ _ raud27_4) s
  · exact m27_4.fullRapid_ok n27_4 rearHeaders rfl (front_dom rdom27_4) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half274 F27_4 table27_4 step274 27 9 7
noncomputable def z27_4 := front 27 step274
noncomputable def summary27_4 := front 27 table27_4
theorem ribbon27_4 : Ribbon.check n27_4 summary27_4 = true := by decide +kernel
theorem fdom27_4 (s t : Fin 2) : n27_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_27_4_1 : part 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_27_4_2 : part 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_27_4_3 : part 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_27_4_4 : part 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_27_4_5a : strip 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 7 0 13 = true := by decide +kernel
theorem cf_27_4_5b : strip 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 7 13 21 = true := by decide +kernel
theorem cf_27_4_5 : part 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 7 8 = true := strip_join (by decide) cf_27_4_5a cf_27_4_5b
theorem cf_27_4_6a : strip 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 8 0 12 = true := by decide +kernel
theorem cf_27_4_6b : strip 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 8 12 20 = true := by decide +kernel
theorem cf_27_4_6 : part 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 8 9 = true := strip_join (by decide) cf_27_4_6a cf_27_4_6b
theorem cf_27_4_7 : part 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_27_4_8 : part 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_27_4_9 : part 27 false (Ribbon.bill n27_4 z27_4 summary27_4 frontHeaders) 22 28 = true := by decide +kernel
theorem firstMix27_4 : n27_4.mixedFirst z27_4 0 0 = true := by decide +kernel
theorem lastMix27_4 : n27_4.mixedLast z27_4 0 0 = true := by decide +kernel

theorem t27_4 : Certified n27_4 false frontHeaders g27_4 step274 (n27_4.listed F27_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n27_4 z27_4 summary27_4 frontHeaders rfl rfl fdom27_4 ribbon27_4 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_27_4_1 cf_27_4_2) cf_27_4_3) cf_27_4_4) cf_27_4_5) cf_27_4_6) cf_27_4_7) cf_27_4_8) cf_27_4_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix27_4 lastMix27_4

theorem paid274 : Earned 27 4 step274 :=
  certified_next paid273 r27_4 t27_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
