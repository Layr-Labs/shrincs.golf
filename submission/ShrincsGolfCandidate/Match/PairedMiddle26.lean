import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 2 at load 26.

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


def g26_2 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step281 R26_2 half262 26 1 9 7
noncomputable def m26_2 := front 26 step281
noncomputable def n26_2 := back 26 half262

theorem rdom26_2 : m26_2.dominates 0 0 = true := by decide +kernel
theorem raud26_2 : m26_2.shortAudit R26_2 0 g26_2 = true := by decide +kernel

theorem r26_2 : Certified m26_2 true rearHeaders g26_2 half262 (m26_2.listed R26_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m26_2.complete_audit _ _ _ raud26_2) s
  · exact m26_2.fullRapid_ok n26_2 rearHeaders rfl (front_dom rdom26_2) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half262 F26_2 table26_2 step262 26 9 7
noncomputable def z26_2 := front 26 step262
noncomputable def summary26_2 := front 26 table26_2
theorem ribbon26_2 : Ribbon.check n26_2 summary26_2 = true := by decide +kernel
theorem fdom26_2 (s t : Fin 2) : n26_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_26_2_1 : part 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_26_2_2 : part 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_26_2_3 : part 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_26_2_4 : part 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_26_2_5a : strip 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 7 0 12 = true := by decide +kernel
theorem cf_26_2_5b : strip 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 7 12 20 = true := by decide +kernel
theorem cf_26_2_5 : part 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 7 8 = true := strip_join (by decide) cf_26_2_5a cf_26_2_5b
theorem cf_26_2_6a : strip 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 8 0 11 = true := by decide +kernel
theorem cf_26_2_6b : strip 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 8 11 19 = true := by decide +kernel
theorem cf_26_2_6 : part 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 8 9 = true := strip_join (by decide) cf_26_2_6a cf_26_2_6b
theorem cf_26_2_7 : part 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_26_2_8 : part 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_26_2_9 : part 26 false (Ribbon.bill n26_2 z26_2 summary26_2 frontHeaders) 22 27 = true := by decide +kernel
theorem firstMix26_2 : n26_2.mixedFirst z26_2 0 0 = true := by decide +kernel
theorem lastMix26_2 : n26_2.mixedLast z26_2 0 0 = true := by decide +kernel

theorem t26_2 : Certified n26_2 false frontHeaders g26_2 step262 (n26_2.listed F26_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n26_2 z26_2 summary26_2 frontHeaders rfl rfl fdom26_2 ribbon26_2 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_26_2_1 cf_26_2_2) cf_26_2_3) cf_26_2_4) cf_26_2_5) cf_26_2_6) cf_26_2_7) cf_26_2_8) cf_26_2_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix26_2 lastMix26_2

theorem paid262 : Earned 26 2 step262 :=
  certified_next (first_at 26 (by decide)) r26_2 t26_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 26.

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


def g26_3 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step262 R26_3 half263 26 1 9 7
noncomputable def m26_3 := front 26 step262
noncomputable def n26_3 := back 26 half263

theorem rdom26_3 : m26_3.dominates 0 0 = true := by decide +kernel
theorem raud26_3 : m26_3.shortAudit R26_3 0 g26_3 = true := by decide +kernel

theorem r26_3 : Certified m26_3 true rearHeaders g26_3 half263 (m26_3.listed R26_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m26_3.complete_audit _ _ _ raud26_3) s
  · exact m26_3.fullRapid_ok n26_3 rearHeaders rfl (front_dom rdom26_3) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half263 F26_3 table26_3 step263 26 9 7
noncomputable def z26_3 := front 26 step263
noncomputable def summary26_3 := front 26 table26_3
theorem ribbon26_3 : Ribbon.check n26_3 summary26_3 = true := by decide +kernel
theorem fdom26_3 (s t : Fin 2) : n26_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_26_3_1 : part 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_26_3_2 : part 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_26_3_3 : part 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_26_3_4 : part 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_26_3_5a : strip 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 7 0 12 = true := by decide +kernel
theorem cf_26_3_5b : strip 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 7 12 20 = true := by decide +kernel
theorem cf_26_3_5 : part 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 7 8 = true := strip_join (by decide) cf_26_3_5a cf_26_3_5b
theorem cf_26_3_6a : strip 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 8 0 11 = true := by decide +kernel
theorem cf_26_3_6b : strip 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 8 11 19 = true := by decide +kernel
theorem cf_26_3_6 : part 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 8 9 = true := strip_join (by decide) cf_26_3_6a cf_26_3_6b
theorem cf_26_3_7 : part 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_26_3_8 : part 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_26_3_9 : part 26 false (Ribbon.bill n26_3 z26_3 summary26_3 frontHeaders) 22 27 = true := by decide +kernel
theorem firstMix26_3 : n26_3.mixedFirst z26_3 0 0 = true := by decide +kernel
theorem lastMix26_3 : n26_3.mixedLast z26_3 0 0 = true := by decide +kernel

theorem t26_3 : Certified n26_3 false frontHeaders g26_3 step263 (n26_3.listed F26_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n26_3 z26_3 summary26_3 frontHeaders rfl rfl fdom26_3 ribbon26_3 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_26_3_1 cf_26_3_2) cf_26_3_3) cf_26_3_4) cf_26_3_5) cf_26_3_6) cf_26_3_7) cf_26_3_8) cf_26_3_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix26_3 lastMix26_3

theorem paid263 : Earned 26 3 step263 :=
  certified_next paid262 r26_3 t26_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 26.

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


def g26_4 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step263 R26_4 half264 26 1 9 7
noncomputable def m26_4 := front 26 step263
noncomputable def n26_4 := back 26 half264

theorem rdom26_4 : m26_4.dominates 0 0 = true := by decide +kernel
theorem raud26_4 : m26_4.shortAudit R26_4 0 g26_4 = true := by decide +kernel

theorem r26_4 : Certified m26_4 true rearHeaders g26_4 half264 (m26_4.listed R26_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m26_4.complete_audit _ _ _ raud26_4) s
  · exact m26_4.fullRapid_ok n26_4 rearHeaders rfl (front_dom rdom26_4) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half264 F26_4 table26_4 step264 26 9 7
noncomputable def z26_4 := front 26 step264
noncomputable def summary26_4 := front 26 table26_4
theorem ribbon26_4 : Ribbon.check n26_4 summary26_4 = true := by decide +kernel
theorem fdom26_4 (s t : Fin 2) : n26_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_26_4_1 : part 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_26_4_2 : part 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_26_4_3 : part 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_26_4_4 : part 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_26_4_5a : strip 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 7 0 12 = true := by decide +kernel
theorem cf_26_4_5b : strip 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 7 12 20 = true := by decide +kernel
theorem cf_26_4_5 : part 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 7 8 = true := strip_join (by decide) cf_26_4_5a cf_26_4_5b
theorem cf_26_4_6a : strip 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 8 0 11 = true := by decide +kernel
theorem cf_26_4_6b : strip 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 8 11 19 = true := by decide +kernel
theorem cf_26_4_6 : part 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 8 9 = true := strip_join (by decide) cf_26_4_6a cf_26_4_6b
theorem cf_26_4_7 : part 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_26_4_8 : part 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_26_4_9 : part 26 false (Ribbon.bill n26_4 z26_4 summary26_4 frontHeaders) 22 27 = true := by decide +kernel
theorem firstMix26_4 : n26_4.mixedFirst z26_4 0 0 = true := by decide +kernel
theorem lastMix26_4 : n26_4.mixedLast z26_4 0 0 = true := by decide +kernel

theorem t26_4 : Certified n26_4 false frontHeaders g26_4 step264 (n26_4.listed F26_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n26_4 z26_4 summary26_4 frontHeaders rfl rfl fdom26_4 ribbon26_4 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_26_4_1 cf_26_4_2) cf_26_4_3) cf_26_4_4) cf_26_4_5) cf_26_4_6) cf_26_4_7) cf_26_4_8) cf_26_4_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix26_4 lastMix26_4

theorem paid264 : Earned 26 4 step264 :=
  certified_next paid263 r26_4 t26_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
