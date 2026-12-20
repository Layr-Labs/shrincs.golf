import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight

-- 2026-12-19, Kasimir. Paired update 2 at load 14.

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



lightCard step281 R14_2 half142 14 1 4 3
noncomputable def m14_2 := front 14 step281
noncomputable def n14_2 := back 14 half142

theorem rdom14_2 : m14_2.dominates 0 0 = true := by decide +kernel
theorem raud14_2 : m14_2.shortAudit R14_2 0 Gradient.main = true := by decide +kernel

theorem r14_2 : Certified m14_2 true rearHeaders Gradient.main half142 (m14_2.listed R14_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m14_2.complete_audit _ _ _ raud14_2) s
  · exact m14_2.fullRapid_ok n14_2 rearHeaders rfl (front_dom rdom14_2) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half142 F14_2 table14_2 step142 14 4 3
noncomputable def z14_2 := front 14 step142
noncomputable def summary14_2 := front 14 table14_2
theorem ribbon14_2 : Ribbon.check n14_2 summary14_2 = true := by decide +kernel
theorem fdom14_2 (s t : Fin 2) : n14_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix14_2 : n14_2.mixedFirst z14_2 0 0 = true := by decide +kernel
theorem lastMix14_2 : n14_2.mixedLast z14_2 0 0 = true := by decide +kernel

theorem t14_2 : Certified n14_2 false frontHeaders Gradient.main step142 (n14_2.listed F14_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n14_2 z14_2 summary14_2 frontHeaders rfl rfl fdom14_2 ribbon14_2 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix14_2 lastMix14_2

theorem paid142 : Earned 14 2 step142 :=
  certified_next (first_at 14 (by decide)) r14_2 t14_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 14.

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



lightCard step142 R14_3 half143 14 1 4 3
noncomputable def m14_3 := front 14 step142
noncomputable def n14_3 := back 14 half143

theorem rdom14_3 : m14_3.dominates 0 0 = true := by decide +kernel
theorem raud14_3 : m14_3.shortAudit R14_3 0 Gradient.main = true := by decide +kernel

theorem r14_3 : Certified m14_3 true rearHeaders Gradient.main half143 (m14_3.listed R14_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m14_3.complete_audit _ _ _ raud14_3) s
  · exact m14_3.fullRapid_ok n14_3 rearHeaders rfl (front_dom rdom14_3) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half143 F14_3 table14_3 step143 14 4 3
noncomputable def z14_3 := front 14 step143
noncomputable def summary14_3 := front 14 table14_3
theorem ribbon14_3 : Ribbon.check n14_3 summary14_3 = true := by decide +kernel
theorem fdom14_3 (s t : Fin 2) : n14_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix14_3 : n14_3.mixedFirst z14_3 0 0 = true := by decide +kernel
theorem lastMix14_3 : n14_3.mixedLast z14_3 0 0 = true := by decide +kernel

theorem t14_3 : Certified n14_3 false frontHeaders Gradient.main step143 (n14_3.listed F14_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n14_3 z14_3 summary14_3 frontHeaders rfl rfl fdom14_3 ribbon14_3 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix14_3 lastMix14_3

theorem paid143 : Earned 14 3 step143 :=
  certified_next paid142 r14_3 t14_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 14.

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



lightCard step143 R14_4 half144 14 1 4 3
noncomputable def m14_4 := front 14 step143
noncomputable def n14_4 := back 14 half144

theorem rdom14_4 : m14_4.dominates 0 0 = true := by decide +kernel
theorem raud14_4 : m14_4.shortAudit R14_4 0 Gradient.main = true := by decide +kernel

theorem r14_4 : Certified m14_4 true rearHeaders Gradient.main half144 (m14_4.listed R14_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m14_4.complete_audit _ _ _ raud14_4) s
  · exact m14_4.fullRapid_ok n14_4 rearHeaders rfl (front_dom rdom14_4) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half144 F14_4 table14_4 step144 14 4 3
noncomputable def z14_4 := front 14 step144
noncomputable def summary14_4 := front 14 table14_4
theorem ribbon14_4 : Ribbon.check n14_4 summary14_4 = true := by decide +kernel
theorem fdom14_4 (s t : Fin 2) : n14_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix14_4 : n14_4.mixedFirst z14_4 0 0 = true := by decide +kernel
theorem lastMix14_4 : n14_4.mixedLast z14_4 0 0 = true := by decide +kernel

theorem t14_4 : Certified n14_4 false frontHeaders Gradient.main step144 (n14_4.listed F14_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n14_4 z14_4 summary14_4 frontHeaders rfl rfl fdom14_4 ribbon14_4 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix14_4 lastMix14_4

theorem paid144 : Earned 14 4 step144 :=
  certified_next paid143 r14_4 t14_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 14.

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



lightCard step144 R14_5 half145 14 1 4 3
noncomputable def m14_5 := front 14 step144
noncomputable def n14_5 := back 14 half145

theorem rdom14_5 : m14_5.dominates 0 0 = true := by decide +kernel
theorem raud14_5 : m14_5.shortAudit R14_5 0 Gradient.main = true := by decide +kernel

theorem r14_5 : Certified m14_5 true rearHeaders Gradient.main half145 (m14_5.listed R14_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m14_5.complete_audit _ _ _ raud14_5) s
  · exact m14_5.fullRapid_ok n14_5 rearHeaders rfl (front_dom rdom14_5) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half145 F14_5 table14_5 step145 14 4 3
noncomputable def z14_5 := front 14 step145
noncomputable def summary14_5 := front 14 table14_5
theorem ribbon14_5 : Ribbon.check n14_5 summary14_5 = true := by decide +kernel
theorem fdom14_5 (s t : Fin 2) : n14_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix14_5 : n14_5.mixedFirst z14_5 0 0 = true := by decide +kernel
theorem lastMix14_5 : n14_5.mixedLast z14_5 0 0 = true := by decide +kernel

theorem t14_5 : Certified n14_5 false frontHeaders Gradient.main step145 (n14_5.listed F14_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n14_5 z14_5 summary14_5 frontHeaders rfl rfl fdom14_5 ribbon14_5 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix14_5 lastMix14_5

theorem paid145 : Earned 14 5 step145 :=
  certified_next paid144 r14_5 t14_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 14.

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



lightCard step145 R14_6 half146 14 1 4 3
noncomputable def m14_6 := front 14 step145
noncomputable def n14_6 := back 14 half146

theorem rdom14_6 : m14_6.dominates 0 0 = true := by decide +kernel
theorem raud14_6 : m14_6.shortAudit R14_6 0 Gradient.main = true := by decide +kernel

theorem r14_6 : Certified m14_6 true rearHeaders Gradient.main half146 (m14_6.listed R14_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m14_6.complete_audit _ _ _ raud14_6) s
  · exact m14_6.fullRapid_ok n14_6 rearHeaders rfl (front_dom rdom14_6) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half146 F14_6 table14_6 step146 14 4 3
noncomputable def z14_6 := front 14 step146
noncomputable def summary14_6 := front 14 table14_6
theorem ribbon14_6 : Ribbon.check n14_6 summary14_6 = true := by decide +kernel
theorem fdom14_6 (s t : Fin 2) : n14_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix14_6 : n14_6.mixedFirst z14_6 0 0 = true := by decide +kernel
theorem lastMix14_6 : n14_6.mixedLast z14_6 0 0 = true := by decide +kernel

theorem t14_6 : Certified n14_6 false frontHeaders Gradient.main step146 (n14_6.listed F14_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n14_6 z14_6 summary14_6 frontHeaders rfl rfl fdom14_6 ribbon14_6 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix14_6 lastMix14_6

theorem paid146 : Earned 14 6 step146 :=
  certified_next paid145 r14_6 t14_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 14.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step146 single14 joint14 14
noncomputable def batch14 : Book := ⟨single14,joint14⟩

theorem single_ok14 (c : ℕ) (hc : c < 14) :
    checkSingle 14 step146 batch14 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok14 (h : ℕ) (hh : h ≤ depth 14) :
    Draft.checkBlock 14 step146 batch14 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid14 : Valid 14 step146 batch14 :=
  Draft.validBy single_ok14 joint_ok14

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed

-- 2026-12-19, Kasimir. Paired update 2 at load 15.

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



lightCard step281 R15_2 half152 15 1 4 3
noncomputable def m15_2 := front 15 step281
noncomputable def n15_2 := back 15 half152

theorem rdom15_2 : m15_2.dominates 0 0 = true := by decide +kernel
theorem raud15_2 : m15_2.shortAudit R15_2 0 Gradient.main = true := by decide +kernel

theorem r15_2 : Certified m15_2 true rearHeaders Gradient.main half152 (m15_2.listed R15_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m15_2.complete_audit _ _ _ raud15_2) s
  · exact m15_2.fullRapid_ok n15_2 rearHeaders rfl (front_dom rdom15_2) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half152 F15_2 table15_2 step152 15 4 3
noncomputable def z15_2 := front 15 step152
noncomputable def summary15_2 := front 15 table15_2
theorem ribbon15_2 : Ribbon.check n15_2 summary15_2 = true := by decide +kernel
theorem fdom15_2 (s t : Fin 2) : n15_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix15_2 : n15_2.mixedFirst z15_2 0 0 = true := by decide +kernel
theorem lastMix15_2 : n15_2.mixedLast z15_2 0 0 = true := by decide +kernel

theorem t15_2 : Certified n15_2 false frontHeaders Gradient.main step152 (n15_2.listed F15_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n15_2 z15_2 summary15_2 frontHeaders rfl rfl fdom15_2 ribbon15_2 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix15_2 lastMix15_2

theorem paid152 : Earned 15 2 step152 :=
  certified_next (first_at 15 (by decide)) r15_2 t15_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 15.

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



lightCard step152 R15_3 half153 15 1 4 3
noncomputable def m15_3 := front 15 step152
noncomputable def n15_3 := back 15 half153

theorem rdom15_3 : m15_3.dominates 0 0 = true := by decide +kernel
theorem raud15_3 : m15_3.shortAudit R15_3 0 Gradient.main = true := by decide +kernel

theorem r15_3 : Certified m15_3 true rearHeaders Gradient.main half153 (m15_3.listed R15_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m15_3.complete_audit _ _ _ raud15_3) s
  · exact m15_3.fullRapid_ok n15_3 rearHeaders rfl (front_dom rdom15_3) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half153 F15_3 table15_3 step153 15 4 3
noncomputable def z15_3 := front 15 step153
noncomputable def summary15_3 := front 15 table15_3
theorem ribbon15_3 : Ribbon.check n15_3 summary15_3 = true := by decide +kernel
theorem fdom15_3 (s t : Fin 2) : n15_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix15_3 : n15_3.mixedFirst z15_3 0 0 = true := by decide +kernel
theorem lastMix15_3 : n15_3.mixedLast z15_3 0 0 = true := by decide +kernel

theorem t15_3 : Certified n15_3 false frontHeaders Gradient.main step153 (n15_3.listed F15_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n15_3 z15_3 summary15_3 frontHeaders rfl rfl fdom15_3 ribbon15_3 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix15_3 lastMix15_3

theorem paid153 : Earned 15 3 step153 :=
  certified_next paid152 r15_3 t15_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 15.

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



lightCard step153 R15_4 half154 15 1 4 3
noncomputable def m15_4 := front 15 step153
noncomputable def n15_4 := back 15 half154

theorem rdom15_4 : m15_4.dominates 0 0 = true := by decide +kernel
theorem raud15_4 : m15_4.shortAudit R15_4 0 Gradient.main = true := by decide +kernel

theorem r15_4 : Certified m15_4 true rearHeaders Gradient.main half154 (m15_4.listed R15_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m15_4.complete_audit _ _ _ raud15_4) s
  · exact m15_4.fullRapid_ok n15_4 rearHeaders rfl (front_dom rdom15_4) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half154 F15_4 table15_4 step154 15 4 3
noncomputable def z15_4 := front 15 step154
noncomputable def summary15_4 := front 15 table15_4
theorem ribbon15_4 : Ribbon.check n15_4 summary15_4 = true := by decide +kernel
theorem fdom15_4 (s t : Fin 2) : n15_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix15_4 : n15_4.mixedFirst z15_4 0 0 = true := by decide +kernel
theorem lastMix15_4 : n15_4.mixedLast z15_4 0 0 = true := by decide +kernel

theorem t15_4 : Certified n15_4 false frontHeaders Gradient.main step154 (n15_4.listed F15_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n15_4 z15_4 summary15_4 frontHeaders rfl rfl fdom15_4 ribbon15_4 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix15_4 lastMix15_4

theorem paid154 : Earned 15 4 step154 :=
  certified_next paid153 r15_4 t15_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 15.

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



lightCard step154 R15_5 half155 15 1 4 3
noncomputable def m15_5 := front 15 step154
noncomputable def n15_5 := back 15 half155

theorem rdom15_5 : m15_5.dominates 0 0 = true := by decide +kernel
theorem raud15_5 : m15_5.shortAudit R15_5 0 Gradient.main = true := by decide +kernel

theorem r15_5 : Certified m15_5 true rearHeaders Gradient.main half155 (m15_5.listed R15_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m15_5.complete_audit _ _ _ raud15_5) s
  · exact m15_5.fullRapid_ok n15_5 rearHeaders rfl (front_dom rdom15_5) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half155 F15_5 table15_5 step155 15 4 3
noncomputable def z15_5 := front 15 step155
noncomputable def summary15_5 := front 15 table15_5
theorem ribbon15_5 : Ribbon.check n15_5 summary15_5 = true := by decide +kernel
theorem fdom15_5 (s t : Fin 2) : n15_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix15_5 : n15_5.mixedFirst z15_5 0 0 = true := by decide +kernel
theorem lastMix15_5 : n15_5.mixedLast z15_5 0 0 = true := by decide +kernel

theorem t15_5 : Certified n15_5 false frontHeaders Gradient.main step155 (n15_5.listed F15_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n15_5 z15_5 summary15_5 frontHeaders rfl rfl fdom15_5 ribbon15_5 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix15_5 lastMix15_5

theorem paid155 : Earned 15 5 step155 :=
  certified_next paid154 r15_5 t15_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 15.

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



lightCard step155 R15_6 half156 15 1 4 3
noncomputable def m15_6 := front 15 step155
noncomputable def n15_6 := back 15 half156

theorem rdom15_6 : m15_6.dominates 0 0 = true := by decide +kernel
theorem raud15_6 : m15_6.shortAudit R15_6 0 Gradient.main = true := by decide +kernel

theorem r15_6 : Certified m15_6 true rearHeaders Gradient.main half156 (m15_6.listed R15_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m15_6.complete_audit _ _ _ raud15_6) s
  · exact m15_6.fullRapid_ok n15_6 rearHeaders rfl (front_dom rdom15_6) (ranged%[5,8,10])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7])
    exact (ranged%[7])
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


ribbonCard half156 F15_6 table15_6 step156 15 4 3
noncomputable def z15_6 := front 15 step156
noncomputable def summary15_6 := front 15 table15_6
theorem ribbon15_6 : Ribbon.check n15_6 summary15_6 = true := by decide +kernel
theorem fdom15_6 (s t : Fin 2) : n15_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix15_6 : n15_6.mixedFirst z15_6 0 0 = true := by decide +kernel
theorem lastMix15_6 : n15_6.mixedLast z15_6 0 0 = true := by decide +kernel

theorem t15_6 : Certified n15_6 false frontHeaders Gradient.main step156 (n15_6.listed F15_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n15_6 z15_6 summary15_6 frontHeaders rfl rfl fdom15_6 ribbon15_6 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix15_6 lastMix15_6

theorem paid156 : Earned 15 6 step156 :=
  certified_next paid155 r15_6 t15_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 15.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step156 single15 joint15 15
noncomputable def batch15 : Book := ⟨single15,joint15⟩

theorem single_ok15 (c : ℕ) (hc : c < 15) :
    checkSingle 15 step156 batch15 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok15 (h : ℕ) (hh : h ≤ depth 15) :
    Draft.checkBlock 15 step156 batch15 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid15 : Valid 15 step156 batch15 :=
  Draft.validBy single_ok15 joint_ok15

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
