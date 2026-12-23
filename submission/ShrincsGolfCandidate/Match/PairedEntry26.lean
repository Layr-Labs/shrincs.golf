import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedMiddle26
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 5 at load 26.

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


def g26_5 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step264 R26_5 half265 26 1 9 7
noncomputable def m26_5 := front 26 step264
noncomputable def n26_5 := back 26 half265

theorem rdom26_5 : m26_5.dominates 0 0 = true := by decide +kernel
theorem raud26_5 : m26_5.shortAudit R26_5 0 g26_5 = true := by decide +kernel

theorem r26_5 : Certified m26_5 true rearHeaders g26_5 half265 (m26_5.listed R26_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m26_5.complete_audit _ _ _ raud26_5) s
  · exact m26_5.fullRapid_ok n26_5 rearHeaders rfl (front_dom rdom26_5) (ranged%[6,9,15,21])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7,12,21])
    exact (ranged%[7,12,21])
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


ribbonCard half265 F26_5 table26_5 step265 26 9 7
noncomputable def z26_5 := front 26 step265
noncomputable def summary26_5 := front 26 table26_5
theorem ribbon26_5 : Ribbon.check n26_5 summary26_5 = true := by decide +kernel
theorem fdom26_5 (s t : Fin 2) : n26_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_26_5_A : part 26 false (Ribbon.bill n26_5 z26_5 summary26_5 frontHeaders) 0 7 = true := part_join (b := 5) (by decide +kernel) (by decide +kernel)
theorem cf_26_5_B : part 26 false (Ribbon.bill n26_5 z26_5 summary26_5 frontHeaders) 7 9 = true := by decide +kernel
theorem cf_26_5_C : part 26 false (Ribbon.bill n26_5 z26_5 summary26_5 frontHeaders) 9 27 = true := by decide +kernel
theorem firstMix26_5 : n26_5.mixedFirst z26_5 0 0 = true := by mixK
theorem lastMix26_5 : n26_5.mixedLast z26_5 0 0 = true := by mixK

theorem t26_5 : Certified n26_5 false frontHeaders g26_5 step265 (n26_5.listed F26_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n26_5 z26_5 summary26_5 frontHeaders rfl rfl fdom26_5 ribbon26_5 (scanned_parts (part_join (part_join cf_26_5_A cf_26_5_B) cf_26_5_C))
  · decide +kernel
  · exact (ranged%[9,18])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix26_5 lastMix26_5

theorem paid265 : Earned 26 5 step265 :=
  certified_next paid264 r26_5 t26_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 26.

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


def g26_6 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step265 R26_6 half266 26 1 9 7
noncomputable def m26_6 := front 26 step265
noncomputable def n26_6 := back 26 half266

theorem rdom26_6 : m26_6.dominates 0 0 = true := by decide +kernel
theorem raud26_6 : m26_6.shortAudit R26_6 0 g26_6 = true := by decide +kernel

theorem r26_6 : Certified m26_6 true rearHeaders g26_6 half266 (m26_6.listed R26_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m26_6.complete_audit _ _ _ raud26_6) s
  · exact m26_6.fullRapid_ok n26_6 rearHeaders rfl (front_dom rdom26_6) (ranged%[6,9,15,21])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7,12,21])
    exact (ranged%[7,12,21])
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


ribbonCard half266 F26_6 table26_6 step266 26 9 7
noncomputable def z26_6 := front 26 step266
noncomputable def summary26_6 := front 26 table26_6
theorem ribbon26_6 : Ribbon.check n26_6 summary26_6 = true := by decide +kernel
theorem fdom26_6 (s t : Fin 2) : n26_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_26_6_A : part 26 false (Ribbon.bill n26_6 z26_6 summary26_6 frontHeaders) 0 7 = true := part_join (b := 5) (by decide +kernel) (by decide +kernel)
theorem cf_26_6_B : part 26 false (Ribbon.bill n26_6 z26_6 summary26_6 frontHeaders) 7 9 = true := by decide +kernel
theorem cf_26_6_C : part 26 false (Ribbon.bill n26_6 z26_6 summary26_6 frontHeaders) 9 27 = true := by decide +kernel
theorem firstMix26_6 : n26_6.mixedFirst z26_6 0 0 = true := by mixK
theorem lastMix26_6 : n26_6.mixedLast z26_6 0 0 = true := by mixK

theorem t26_6 : Certified n26_6 false frontHeaders g26_6 step266 (n26_6.listed F26_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n26_6 z26_6 summary26_6 frontHeaders rfl rfl fdom26_6 ribbon26_6 (scanned_parts (part_join (part_join cf_26_6_A cf_26_6_B) cf_26_6_C))
  · decide +kernel
  · exact (ranged%[9,18])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix26_6 lastMix26_6

theorem paid266 : Earned 26 6 step266 :=
  certified_next paid265 r26_6 t26_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 26.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step266 single26 joint26 26
noncomputable def batch26 : Book := ⟨single26,joint26⟩

theorem single_ok26 (c : ℕ) (hc : c < 26) :
    checkSingle 26 step266 batch26 c = true := by
  rw [← checkSingleF_eq]; interval_cases c <;> decide +kernel

theorem joint_ok26 (h : ℕ) (hh : h ≤ depth 26) :
    Draft.checkBlock 26 step266 batch26 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid26 : Valid 26 step266 batch26 :=
  Draft.validBy single_ok26 joint_ok26

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
