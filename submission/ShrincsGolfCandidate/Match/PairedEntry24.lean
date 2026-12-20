import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight

-- 2026-12-19, Kasimir. Paired update 2 at load 24.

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


def g24_2 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step281 R24_2 half242 24 1 9 7
noncomputable def m24_2 := front 24 step281
noncomputable def n24_2 := back 24 half242

theorem rdom24_2 : m24_2.dominates 0 0 = true := by decide +kernel
theorem raud24_2 : m24_2.shortAudit R24_2 0 g24_2 = true := by decide +kernel

theorem r24_2 : Certified m24_2 true rearHeaders g24_2 half242 (m24_2.listed R24_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m24_2.complete_audit _ _ _ raud24_2) s
  · exact m24_2.fullRapid_ok n24_2 rearHeaders rfl (front_dom rdom24_2) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half242 F24_2 table24_2 step242 24 9 7
noncomputable def z24_2 := front 24 step242
noncomputable def summary24_2 := front 24 table24_2
theorem ribbon24_2 : Ribbon.check n24_2 summary24_2 = true := by decide +kernel
theorem fdom24_2 (s t : Fin 2) : n24_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix24_2 : n24_2.mixedFirst z24_2 0 0 = true := by decide +kernel
theorem lastMix24_2 : n24_2.mixedLast z24_2 0 0 = true := by decide +kernel

theorem t24_2 : Certified n24_2 false frontHeaders g24_2 step242 (n24_2.listed F24_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n24_2 z24_2 summary24_2 frontHeaders rfl rfl fdom24_2 ribbon24_2 (ranged%[3,5,6,7,8,9,16,22])
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix24_2 lastMix24_2

theorem paid242 : Earned 24 2 step242 :=
  certified_next (first_at 24 (by decide)) r24_2 t24_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 24.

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


def g24_3 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step242 R24_3 half243 24 1 9 7
noncomputable def m24_3 := front 24 step242
noncomputable def n24_3 := back 24 half243

theorem rdom24_3 : m24_3.dominates 0 0 = true := by decide +kernel
theorem raud24_3 : m24_3.shortAudit R24_3 0 g24_3 = true := by decide +kernel

theorem r24_3 : Certified m24_3 true rearHeaders g24_3 half243 (m24_3.listed R24_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m24_3.complete_audit _ _ _ raud24_3) s
  · exact m24_3.fullRapid_ok n24_3 rearHeaders rfl (front_dom rdom24_3) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half243 F24_3 table24_3 step243 24 9 7
noncomputable def z24_3 := front 24 step243
noncomputable def summary24_3 := front 24 table24_3
theorem ribbon24_3 : Ribbon.check n24_3 summary24_3 = true := by decide +kernel
theorem fdom24_3 (s t : Fin 2) : n24_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix24_3 : n24_3.mixedFirst z24_3 0 0 = true := by decide +kernel
theorem lastMix24_3 : n24_3.mixedLast z24_3 0 0 = true := by decide +kernel

theorem t24_3 : Certified n24_3 false frontHeaders g24_3 step243 (n24_3.listed F24_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n24_3 z24_3 summary24_3 frontHeaders rfl rfl fdom24_3 ribbon24_3 (ranged%[3,5,6,7,8,9,16,22])
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix24_3 lastMix24_3

theorem paid243 : Earned 24 3 step243 :=
  certified_next paid242 r24_3 t24_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 24.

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


def g24_4 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step243 R24_4 half244 24 1 9 7
noncomputable def m24_4 := front 24 step243
noncomputable def n24_4 := back 24 half244

theorem rdom24_4 : m24_4.dominates 0 0 = true := by decide +kernel
theorem raud24_4 : m24_4.shortAudit R24_4 0 g24_4 = true := by decide +kernel

theorem r24_4 : Certified m24_4 true rearHeaders g24_4 half244 (m24_4.listed R24_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m24_4.complete_audit _ _ _ raud24_4) s
  · exact m24_4.fullRapid_ok n24_4 rearHeaders rfl (front_dom rdom24_4) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half244 F24_4 table24_4 step244 24 9 7
noncomputable def z24_4 := front 24 step244
noncomputable def summary24_4 := front 24 table24_4
theorem ribbon24_4 : Ribbon.check n24_4 summary24_4 = true := by decide +kernel
theorem fdom24_4 (s t : Fin 2) : n24_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix24_4 : n24_4.mixedFirst z24_4 0 0 = true := by decide +kernel
theorem lastMix24_4 : n24_4.mixedLast z24_4 0 0 = true := by decide +kernel

theorem t24_4 : Certified n24_4 false frontHeaders g24_4 step244 (n24_4.listed F24_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n24_4 z24_4 summary24_4 frontHeaders rfl rfl fdom24_4 ribbon24_4 (ranged%[3,5,6,7,8,9,16,22])
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix24_4 lastMix24_4

theorem paid244 : Earned 24 4 step244 :=
  certified_next paid243 r24_4 t24_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 24.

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


def g24_5 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step244 R24_5 half245 24 1 9 7
noncomputable def m24_5 := front 24 step244
noncomputable def n24_5 := back 24 half245

theorem rdom24_5 : m24_5.dominates 0 0 = true := by decide +kernel
theorem raud24_5 : m24_5.shortAudit R24_5 0 g24_5 = true := by decide +kernel

theorem r24_5 : Certified m24_5 true rearHeaders g24_5 half245 (m24_5.listed R24_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m24_5.complete_audit _ _ _ raud24_5) s
  · exact m24_5.fullRapid_ok n24_5 rearHeaders rfl (front_dom rdom24_5) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half245 F24_5 table24_5 step245 24 9 7
noncomputable def z24_5 := front 24 step245
noncomputable def summary24_5 := front 24 table24_5
theorem ribbon24_5 : Ribbon.check n24_5 summary24_5 = true := by decide +kernel
theorem fdom24_5 (s t : Fin 2) : n24_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix24_5 : n24_5.mixedFirst z24_5 0 0 = true := by decide +kernel
theorem lastMix24_5 : n24_5.mixedLast z24_5 0 0 = true := by decide +kernel

theorem t24_5 : Certified n24_5 false frontHeaders g24_5 step245 (n24_5.listed F24_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n24_5 z24_5 summary24_5 frontHeaders rfl rfl fdom24_5 ribbon24_5 (ranged%[3,5,6,7,8,9,16,22])
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix24_5 lastMix24_5

theorem paid245 : Earned 24 5 step245 :=
  certified_next paid244 r24_5 t24_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 24.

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


def g24_6 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step245 R24_6 half246 24 1 9 7
noncomputable def m24_6 := front 24 step245
noncomputable def n24_6 := back 24 half246

theorem rdom24_6 : m24_6.dominates 0 0 = true := by decide +kernel
theorem raud24_6 : m24_6.shortAudit R24_6 0 g24_6 = true := by decide +kernel

theorem r24_6 : Certified m24_6 true rearHeaders g24_6 half246 (m24_6.listed R24_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m24_6.complete_audit _ _ _ raud24_6) s
  · exact m24_6.fullRapid_ok n24_6 rearHeaders rfl (front_dom rdom24_6) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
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


ribbonCard half246 F24_6 table24_6 step246 24 9 7
noncomputable def z24_6 := front 24 step246
noncomputable def summary24_6 := front 24 table24_6
theorem ribbon24_6 : Ribbon.check n24_6 summary24_6 = true := by decide +kernel
theorem fdom24_6 (s t : Fin 2) : n24_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix24_6 : n24_6.mixedFirst z24_6 0 0 = true := by decide +kernel
theorem lastMix24_6 : n24_6.mixedLast z24_6 0 0 = true := by decide +kernel

theorem t24_6 : Certified n24_6 false frontHeaders g24_6 step246 (n24_6.listed F24_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n24_6 z24_6 summary24_6 frontHeaders rfl rfl fdom24_6 ribbon24_6 (ranged%[3,5,6,7,8,9,16,22])
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix24_6 lastMix24_6

theorem paid246 : Earned 24 6 step246 :=
  certified_next paid245 r24_6 t24_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 24.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step246 single24 joint24 24
noncomputable def batch24 : Book := ⟨single24,joint24⟩

theorem single_ok24 (c : ℕ) (hc : c < 24) :
    checkSingle 24 step246 batch24 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok24 (h : ℕ) (hh : h ≤ depth 24) :
    Draft.checkBlock 24 step246 batch24 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid24 : Valid 24 step246 batch24 :=
  Draft.validBy single_ok24 joint_ok24

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
