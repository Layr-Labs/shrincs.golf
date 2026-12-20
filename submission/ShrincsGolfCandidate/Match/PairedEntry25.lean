import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight

-- 2026-12-19, Kasimir. Paired update 2 at load 25.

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


def g25_2 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step281 R25_2 half252 25 1 9 7
noncomputable def m25_2 := front 25 step281
noncomputable def n25_2 := back 25 half252

theorem rdom25_2 : m25_2.dominates 0 0 = true := by decide +kernel
theorem raud25_2 : m25_2.shortAudit R25_2 0 g25_2 = true := by decide +kernel

theorem r25_2 : Certified m25_2 true rearHeaders g25_2 half252 (m25_2.listed R25_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m25_2.complete_audit _ _ _ raud25_2) s
  · exact m25_2.fullRapid_ok n25_2 rearHeaders rfl (front_dom rdom25_2) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half252 F25_2 table25_2 step252 25 9 7
noncomputable def z25_2 := front 25 step252
noncomputable def summary25_2 := front 25 table25_2
theorem ribbon25_2 : Ribbon.check n25_2 summary25_2 = true := by decide +kernel
theorem fdom25_2 (s t : Fin 2) : n25_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_25_2_1 : part 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_25_2_2 : part 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_25_2_3 : part 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_25_2_4 : part 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_25_2_5a : strip 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 7 0 11 = true := by decide +kernel
theorem cf_25_2_5b : strip 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 7 11 19 = true := by decide +kernel
theorem cf_25_2_5 : part 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 7 8 = true := strip_join (by decide) cf_25_2_5a cf_25_2_5b
theorem cf_25_2_6a : strip 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 8 0 11 = true := by decide +kernel
theorem cf_25_2_6b : strip 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 8 11 18 = true := by decide +kernel
theorem cf_25_2_6 : part 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 8 9 = true := strip_join (by decide) cf_25_2_6a cf_25_2_6b
theorem cf_25_2_7 : part 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_25_2_8 : part 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_25_2_9 : part 25 false (Ribbon.bill n25_2 z25_2 summary25_2 frontHeaders) 22 26 = true := by decide +kernel
theorem firstMix25_2 : n25_2.mixedFirst z25_2 0 0 = true := by decide +kernel
theorem lastMix25_2 : n25_2.mixedLast z25_2 0 0 = true := by decide +kernel

theorem t25_2 : Certified n25_2 false frontHeaders g25_2 step252 (n25_2.listed F25_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n25_2 z25_2 summary25_2 frontHeaders rfl rfl fdom25_2 ribbon25_2 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_25_2_1 cf_25_2_2) cf_25_2_3) cf_25_2_4) cf_25_2_5) cf_25_2_6) cf_25_2_7) cf_25_2_8) cf_25_2_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix25_2 lastMix25_2

theorem paid252 : Earned 25 2 step252 :=
  certified_next (first_at 25 (by decide)) r25_2 t25_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 25.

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


def g25_3 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step252 R25_3 half253 25 1 9 7
noncomputable def m25_3 := front 25 step252
noncomputable def n25_3 := back 25 half253

theorem rdom25_3 : m25_3.dominates 0 0 = true := by decide +kernel
theorem raud25_3 : m25_3.shortAudit R25_3 0 g25_3 = true := by decide +kernel

theorem r25_3 : Certified m25_3 true rearHeaders g25_3 half253 (m25_3.listed R25_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m25_3.complete_audit _ _ _ raud25_3) s
  · exact m25_3.fullRapid_ok n25_3 rearHeaders rfl (front_dom rdom25_3) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half253 F25_3 table25_3 step253 25 9 7
noncomputable def z25_3 := front 25 step253
noncomputable def summary25_3 := front 25 table25_3
theorem ribbon25_3 : Ribbon.check n25_3 summary25_3 = true := by decide +kernel
theorem fdom25_3 (s t : Fin 2) : n25_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_25_3_1 : part 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_25_3_2 : part 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_25_3_3 : part 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_25_3_4 : part 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_25_3_5a : strip 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 7 0 11 = true := by decide +kernel
theorem cf_25_3_5b : strip 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 7 11 19 = true := by decide +kernel
theorem cf_25_3_5 : part 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 7 8 = true := strip_join (by decide) cf_25_3_5a cf_25_3_5b
theorem cf_25_3_6a : strip 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 8 0 11 = true := by decide +kernel
theorem cf_25_3_6b : strip 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 8 11 18 = true := by decide +kernel
theorem cf_25_3_6 : part 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 8 9 = true := strip_join (by decide) cf_25_3_6a cf_25_3_6b
theorem cf_25_3_7 : part 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_25_3_8 : part 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_25_3_9 : part 25 false (Ribbon.bill n25_3 z25_3 summary25_3 frontHeaders) 22 26 = true := by decide +kernel
theorem firstMix25_3 : n25_3.mixedFirst z25_3 0 0 = true := by decide +kernel
theorem lastMix25_3 : n25_3.mixedLast z25_3 0 0 = true := by decide +kernel

theorem t25_3 : Certified n25_3 false frontHeaders g25_3 step253 (n25_3.listed F25_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n25_3 z25_3 summary25_3 frontHeaders rfl rfl fdom25_3 ribbon25_3 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_25_3_1 cf_25_3_2) cf_25_3_3) cf_25_3_4) cf_25_3_5) cf_25_3_6) cf_25_3_7) cf_25_3_8) cf_25_3_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix25_3 lastMix25_3

theorem paid253 : Earned 25 3 step253 :=
  certified_next paid252 r25_3 t25_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 25.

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


def g25_4 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step253 R25_4 half254 25 1 9 7
noncomputable def m25_4 := front 25 step253
noncomputable def n25_4 := back 25 half254

theorem rdom25_4 : m25_4.dominates 0 0 = true := by decide +kernel
theorem raud25_4 : m25_4.shortAudit R25_4 0 g25_4 = true := by decide +kernel

theorem r25_4 : Certified m25_4 true rearHeaders g25_4 half254 (m25_4.listed R25_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m25_4.complete_audit _ _ _ raud25_4) s
  · exact m25_4.fullRapid_ok n25_4 rearHeaders rfl (front_dom rdom25_4) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half254 F25_4 table25_4 step254 25 9 7
noncomputable def z25_4 := front 25 step254
noncomputable def summary25_4 := front 25 table25_4
theorem ribbon25_4 : Ribbon.check n25_4 summary25_4 = true := by decide +kernel
theorem fdom25_4 (s t : Fin 2) : n25_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_25_4_1 : part 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_25_4_2 : part 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_25_4_3 : part 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_25_4_4 : part 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_25_4_5a : strip 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 7 0 11 = true := by decide +kernel
theorem cf_25_4_5b : strip 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 7 11 19 = true := by decide +kernel
theorem cf_25_4_5 : part 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 7 8 = true := strip_join (by decide) cf_25_4_5a cf_25_4_5b
theorem cf_25_4_6a : strip 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 8 0 11 = true := by decide +kernel
theorem cf_25_4_6b : strip 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 8 11 18 = true := by decide +kernel
theorem cf_25_4_6 : part 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 8 9 = true := strip_join (by decide) cf_25_4_6a cf_25_4_6b
theorem cf_25_4_7 : part 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_25_4_8 : part 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_25_4_9 : part 25 false (Ribbon.bill n25_4 z25_4 summary25_4 frontHeaders) 22 26 = true := by decide +kernel
theorem firstMix25_4 : n25_4.mixedFirst z25_4 0 0 = true := by decide +kernel
theorem lastMix25_4 : n25_4.mixedLast z25_4 0 0 = true := by decide +kernel

theorem t25_4 : Certified n25_4 false frontHeaders g25_4 step254 (n25_4.listed F25_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n25_4 z25_4 summary25_4 frontHeaders rfl rfl fdom25_4 ribbon25_4 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_25_4_1 cf_25_4_2) cf_25_4_3) cf_25_4_4) cf_25_4_5) cf_25_4_6) cf_25_4_7) cf_25_4_8) cf_25_4_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix25_4 lastMix25_4

theorem paid254 : Earned 25 4 step254 :=
  certified_next paid253 r25_4 t25_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 25.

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


def g25_5 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step254 R25_5 half255 25 1 9 7
noncomputable def m25_5 := front 25 step254
noncomputable def n25_5 := back 25 half255

theorem rdom25_5 : m25_5.dominates 0 0 = true := by decide +kernel
theorem raud25_5 : m25_5.shortAudit R25_5 0 g25_5 = true := by decide +kernel

theorem r25_5 : Certified m25_5 true rearHeaders g25_5 half255 (m25_5.listed R25_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m25_5.complete_audit _ _ _ raud25_5) s
  · exact m25_5.fullRapid_ok n25_5 rearHeaders rfl (front_dom rdom25_5) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half255 F25_5 table25_5 step255 25 9 7
noncomputable def z25_5 := front 25 step255
noncomputable def summary25_5 := front 25 table25_5
theorem ribbon25_5 : Ribbon.check n25_5 summary25_5 = true := by decide +kernel
theorem fdom25_5 (s t : Fin 2) : n25_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_25_5_1 : part 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_25_5_2 : part 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_25_5_3 : part 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_25_5_4 : part 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_25_5_5a : strip 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 7 0 11 = true := by decide +kernel
theorem cf_25_5_5b : strip 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 7 11 19 = true := by decide +kernel
theorem cf_25_5_5 : part 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 7 8 = true := strip_join (by decide) cf_25_5_5a cf_25_5_5b
theorem cf_25_5_6a : strip 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 8 0 11 = true := by decide +kernel
theorem cf_25_5_6b : strip 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 8 11 18 = true := by decide +kernel
theorem cf_25_5_6 : part 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 8 9 = true := strip_join (by decide) cf_25_5_6a cf_25_5_6b
theorem cf_25_5_7 : part 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_25_5_8 : part 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_25_5_9 : part 25 false (Ribbon.bill n25_5 z25_5 summary25_5 frontHeaders) 22 26 = true := by decide +kernel
theorem firstMix25_5 : n25_5.mixedFirst z25_5 0 0 = true := by decide +kernel
theorem lastMix25_5 : n25_5.mixedLast z25_5 0 0 = true := by decide +kernel

theorem t25_5 : Certified n25_5 false frontHeaders g25_5 step255 (n25_5.listed F25_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n25_5 z25_5 summary25_5 frontHeaders rfl rfl fdom25_5 ribbon25_5 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_25_5_1 cf_25_5_2) cf_25_5_3) cf_25_5_4) cf_25_5_5) cf_25_5_6) cf_25_5_7) cf_25_5_8) cf_25_5_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix25_5 lastMix25_5

theorem paid255 : Earned 25 5 step255 :=
  certified_next paid254 r25_5 t25_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 25.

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


def g25_6 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step255 R25_6 half256 25 1 9 7
noncomputable def m25_6 := front 25 step255
noncomputable def n25_6 := back 25 half256

theorem rdom25_6 : m25_6.dominates 0 0 = true := by decide +kernel
theorem raud25_6 : m25_6.shortAudit R25_6 0 g25_6 = true := by decide +kernel

theorem r25_6 : Certified m25_6 true rearHeaders g25_6 half256 (m25_6.listed R25_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m25_6.complete_audit _ _ _ raud25_6) s
  · exact m25_6.fullRapid_ok n25_6 rearHeaders rfl (front_dom rdom25_6) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half256 F25_6 table25_6 step256 25 9 7
noncomputable def z25_6 := front 25 step256
noncomputable def summary25_6 := front 25 table25_6
theorem ribbon25_6 : Ribbon.check n25_6 summary25_6 = true := by decide +kernel
theorem fdom25_6 (s t : Fin 2) : n25_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_25_6_1 : part 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_25_6_2 : part 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_25_6_3 : part 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_25_6_4 : part 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_25_6_5a : strip 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 7 0 11 = true := by decide +kernel
theorem cf_25_6_5b : strip 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 7 11 19 = true := by decide +kernel
theorem cf_25_6_5 : part 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 7 8 = true := strip_join (by decide) cf_25_6_5a cf_25_6_5b
theorem cf_25_6_6a : strip 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 8 0 11 = true := by decide +kernel
theorem cf_25_6_6b : strip 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 8 11 18 = true := by decide +kernel
theorem cf_25_6_6 : part 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 8 9 = true := strip_join (by decide) cf_25_6_6a cf_25_6_6b
theorem cf_25_6_7 : part 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_25_6_8 : part 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_25_6_9 : part 25 false (Ribbon.bill n25_6 z25_6 summary25_6 frontHeaders) 22 26 = true := by decide +kernel
theorem firstMix25_6 : n25_6.mixedFirst z25_6 0 0 = true := by decide +kernel
theorem lastMix25_6 : n25_6.mixedLast z25_6 0 0 = true := by decide +kernel

theorem t25_6 : Certified n25_6 false frontHeaders g25_6 step256 (n25_6.listed F25_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n25_6 z25_6 summary25_6 frontHeaders rfl rfl fdom25_6 ribbon25_6 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_25_6_1 cf_25_6_2) cf_25_6_3) cf_25_6_4) cf_25_6_5) cf_25_6_6) cf_25_6_7) cf_25_6_8) cf_25_6_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix25_6 lastMix25_6

theorem paid256 : Earned 25 6 step256 :=
  certified_next paid255 r25_6 t25_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 25.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step256 single25 joint25 25
noncomputable def batch25 : Book := ⟨single25,joint25⟩

theorem single_ok25 (c : ℕ) (hc : c < 25) :
    checkSingle 25 step256 batch25 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok25 (h : ℕ) (hh : h ≤ depth 25) :
    Draft.checkBlock 25 step256 batch25 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid25 : Valid 25 step256 batch25 :=
  Draft.validBy single_ok25 joint_ok25

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
