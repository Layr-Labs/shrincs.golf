import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight

-- 2026-12-19, Kasimir. Paired update 2 at load 11.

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



lightCard step281 R11_2 half112 11 1 4 3
noncomputable def m11_2 := front 11 step281
noncomputable def n11_2 := back 11 half112

theorem rdom11_2 : m11_2.dominates 0 0 = true := by decide +kernel
theorem raud11_2 : m11_2.shortAudit R11_2 0 Gradient.main = true := by decide +kernel

theorem r11_2 : Certified m11_2 true rearHeaders Gradient.main half112 (m11_2.listed R11_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m11_2.complete_audit _ _ _ raud11_2) s
  · exact m11_2.fullRapid_ok n11_2 rearHeaders rfl (front_dom rdom11_2) (ranged%[5,9])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[])
    exact (ranged%[])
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


lightCard half112 F11_2 step112 11 0 4 3
noncomputable def z11_2 := front 11 step112
theorem fdom11_2 (s t : Fin 2) : n11_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix11_2 : n11_2.mixedFirst z11_2 0 0 = true := by decide +kernel
theorem lastMix11_2 : n11_2.mixedLast z11_2 0 0 = true := by decide +kernel

theorem t11_2 : Certified n11_2 false frontHeaders Gradient.main step112 (n11_2.listed F11_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n11_2.rapid_ok z11_2 frontHeaders 0 0 rfl fdom11_2 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix11_2 lastMix11_2

theorem paid112 : Earned 11 2 step112 :=
  certified_next (first_at 11 (by decide)) r11_2 t11_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 11.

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



lightCard step112 R11_3 half113 11 1 4 3
noncomputable def m11_3 := front 11 step112
noncomputable def n11_3 := back 11 half113

theorem rdom11_3 : m11_3.dominates 0 0 = true := by decide +kernel
theorem raud11_3 : m11_3.shortAudit R11_3 0 Gradient.main = true := by decide +kernel

theorem r11_3 : Certified m11_3 true rearHeaders Gradient.main half113 (m11_3.listed R11_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m11_3.complete_audit _ _ _ raud11_3) s
  · exact m11_3.fullRapid_ok n11_3 rearHeaders rfl (front_dom rdom11_3) (ranged%[5,9])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[])
    exact (ranged%[])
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


lightCard half113 F11_3 step113 11 0 4 3
noncomputable def z11_3 := front 11 step113
theorem fdom11_3 (s t : Fin 2) : n11_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix11_3 : n11_3.mixedFirst z11_3 0 0 = true := by decide +kernel
theorem lastMix11_3 : n11_3.mixedLast z11_3 0 0 = true := by decide +kernel

theorem t11_3 : Certified n11_3 false frontHeaders Gradient.main step113 (n11_3.listed F11_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n11_3.rapid_ok z11_3 frontHeaders 0 0 rfl fdom11_3 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix11_3 lastMix11_3

theorem paid113 : Earned 11 3 step113 :=
  certified_next paid112 r11_3 t11_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 11.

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



lightCard step113 R11_4 half114 11 1 4 3
noncomputable def m11_4 := front 11 step113
noncomputable def n11_4 := back 11 half114

theorem rdom11_4 : m11_4.dominates 0 0 = true := by decide +kernel
theorem raud11_4 : m11_4.shortAudit R11_4 0 Gradient.main = true := by decide +kernel

theorem r11_4 : Certified m11_4 true rearHeaders Gradient.main half114 (m11_4.listed R11_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m11_4.complete_audit _ _ _ raud11_4) s
  · exact m11_4.fullRapid_ok n11_4 rearHeaders rfl (front_dom rdom11_4) (ranged%[5,9])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[])
    exact (ranged%[])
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


lightCard half114 F11_4 step114 11 0 4 3
noncomputable def z11_4 := front 11 step114
theorem fdom11_4 (s t : Fin 2) : n11_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix11_4 : n11_4.mixedFirst z11_4 0 0 = true := by decide +kernel
theorem lastMix11_4 : n11_4.mixedLast z11_4 0 0 = true := by decide +kernel

theorem t11_4 : Certified n11_4 false frontHeaders Gradient.main step114 (n11_4.listed F11_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n11_4.rapid_ok z11_4 frontHeaders 0 0 rfl fdom11_4 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix11_4 lastMix11_4

theorem paid114 : Earned 11 4 step114 :=
  certified_next paid113 r11_4 t11_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 11.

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



lightCard step114 R11_5 half115 11 1 4 3
noncomputable def m11_5 := front 11 step114
noncomputable def n11_5 := back 11 half115

theorem rdom11_5 : m11_5.dominates 0 0 = true := by decide +kernel
theorem raud11_5 : m11_5.shortAudit R11_5 0 Gradient.main = true := by decide +kernel

theorem r11_5 : Certified m11_5 true rearHeaders Gradient.main half115 (m11_5.listed R11_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m11_5.complete_audit _ _ _ raud11_5) s
  · exact m11_5.fullRapid_ok n11_5 rearHeaders rfl (front_dom rdom11_5) (ranged%[5,9])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[])
    exact (ranged%[])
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


lightCard half115 F11_5 step115 11 0 4 3
noncomputable def z11_5 := front 11 step115
theorem fdom11_5 (s t : Fin 2) : n11_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix11_5 : n11_5.mixedFirst z11_5 0 0 = true := by decide +kernel
theorem lastMix11_5 : n11_5.mixedLast z11_5 0 0 = true := by decide +kernel

theorem t11_5 : Certified n11_5 false frontHeaders Gradient.main step115 (n11_5.listed F11_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n11_5.rapid_ok z11_5 frontHeaders 0 0 rfl fdom11_5 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix11_5 lastMix11_5

theorem paid115 : Earned 11 5 step115 :=
  certified_next paid114 r11_5 t11_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 11.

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



lightCard step115 R11_6 half116 11 1 4 3
noncomputable def m11_6 := front 11 step115
noncomputable def n11_6 := back 11 half116

theorem rdom11_6 : m11_6.dominates 0 0 = true := by decide +kernel
theorem raud11_6 : m11_6.shortAudit R11_6 0 Gradient.main = true := by decide +kernel

theorem r11_6 : Certified m11_6 true rearHeaders Gradient.main half116 (m11_6.listed R11_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m11_6.complete_audit _ _ _ raud11_6) s
  · exact m11_6.fullRapid_ok n11_6 rearHeaders rfl (front_dom rdom11_6) (ranged%[5,9])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[])
    exact (ranged%[])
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


lightCard half116 F11_6 step116 11 0 4 3
noncomputable def z11_6 := front 11 step116
theorem fdom11_6 (s t : Fin 2) : n11_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix11_6 : n11_6.mixedFirst z11_6 0 0 = true := by decide +kernel
theorem lastMix11_6 : n11_6.mixedLast z11_6 0 0 = true := by decide +kernel

theorem t11_6 : Certified n11_6 false frontHeaders Gradient.main step116 (n11_6.listed F11_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n11_6.rapid_ok z11_6 frontHeaders 0 0 rfl fdom11_6 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix11_6 lastMix11_6

theorem paid116 : Earned 11 6 step116 :=
  certified_next paid115 r11_6 t11_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 11.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step116 single11 joint11 11
noncomputable def batch11 : Book := ⟨single11,joint11⟩

theorem single_ok11 (c : ℕ) (hc : c < 11) :
    checkSingle 11 step116 batch11 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok11 (h : ℕ) (hh : h ≤ depth 11) :
    Draft.checkBlock 11 step116 batch11 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid11 : Valid 11 step116 batch11 :=
  Draft.validBy single_ok11 joint_ok11

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed

-- 2026-12-19, Kasimir. Paired update 2 at load 12.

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



lightCard step281 R12_2 half122 12 1 4 3
noncomputable def m12_2 := front 12 step281
noncomputable def n12_2 := back 12 half122

theorem rdom12_2 : m12_2.dominates 0 0 = true := by decide +kernel
theorem raud12_2 : m12_2.shortAudit R12_2 0 Gradient.main = true := by decide +kernel

theorem r12_2 : Certified m12_2 true rearHeaders Gradient.main half122 (m12_2.listed R12_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m12_2.complete_audit _ _ _ raud12_2) s
  · exact m12_2.fullRapid_ok n12_2 rearHeaders rfl (front_dom rdom12_2) (ranged%[5,8,10])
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


lightCard half122 F12_2 step122 12 0 4 3
noncomputable def z12_2 := front 12 step122
theorem fdom12_2 (s t : Fin 2) : n12_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix12_2 : n12_2.mixedFirst z12_2 0 0 = true := by decide +kernel
theorem lastMix12_2 : n12_2.mixedLast z12_2 0 0 = true := by decide +kernel

theorem t12_2 : Certified n12_2 false frontHeaders Gradient.main step122 (n12_2.listed F12_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n12_2.rapid_ok z12_2 frontHeaders 0 0 rfl fdom12_2 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix12_2 lastMix12_2

theorem paid122 : Earned 12 2 step122 :=
  certified_next (first_at 12 (by decide)) r12_2 t12_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 12.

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



lightCard step122 R12_3 half123 12 1 4 3
noncomputable def m12_3 := front 12 step122
noncomputable def n12_3 := back 12 half123

theorem rdom12_3 : m12_3.dominates 0 0 = true := by decide +kernel
theorem raud12_3 : m12_3.shortAudit R12_3 0 Gradient.main = true := by decide +kernel

theorem r12_3 : Certified m12_3 true rearHeaders Gradient.main half123 (m12_3.listed R12_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m12_3.complete_audit _ _ _ raud12_3) s
  · exact m12_3.fullRapid_ok n12_3 rearHeaders rfl (front_dom rdom12_3) (ranged%[5,8,10])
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


lightCard half123 F12_3 step123 12 0 4 3
noncomputable def z12_3 := front 12 step123
theorem fdom12_3 (s t : Fin 2) : n12_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix12_3 : n12_3.mixedFirst z12_3 0 0 = true := by decide +kernel
theorem lastMix12_3 : n12_3.mixedLast z12_3 0 0 = true := by decide +kernel

theorem t12_3 : Certified n12_3 false frontHeaders Gradient.main step123 (n12_3.listed F12_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n12_3.rapid_ok z12_3 frontHeaders 0 0 rfl fdom12_3 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix12_3 lastMix12_3

theorem paid123 : Earned 12 3 step123 :=
  certified_next paid122 r12_3 t12_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 12.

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



lightCard step123 R12_4 half124 12 1 4 3
noncomputable def m12_4 := front 12 step123
noncomputable def n12_4 := back 12 half124

theorem rdom12_4 : m12_4.dominates 0 0 = true := by decide +kernel
theorem raud12_4 : m12_4.shortAudit R12_4 0 Gradient.main = true := by decide +kernel

theorem r12_4 : Certified m12_4 true rearHeaders Gradient.main half124 (m12_4.listed R12_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m12_4.complete_audit _ _ _ raud12_4) s
  · exact m12_4.fullRapid_ok n12_4 rearHeaders rfl (front_dom rdom12_4) (ranged%[5,8,10])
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


lightCard half124 F12_4 step124 12 0 4 3
noncomputable def z12_4 := front 12 step124
theorem fdom12_4 (s t : Fin 2) : n12_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix12_4 : n12_4.mixedFirst z12_4 0 0 = true := by decide +kernel
theorem lastMix12_4 : n12_4.mixedLast z12_4 0 0 = true := by decide +kernel

theorem t12_4 : Certified n12_4 false frontHeaders Gradient.main step124 (n12_4.listed F12_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n12_4.rapid_ok z12_4 frontHeaders 0 0 rfl fdom12_4 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix12_4 lastMix12_4

theorem paid124 : Earned 12 4 step124 :=
  certified_next paid123 r12_4 t12_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 12.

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



lightCard step124 R12_5 half125 12 1 4 3
noncomputable def m12_5 := front 12 step124
noncomputable def n12_5 := back 12 half125

theorem rdom12_5 : m12_5.dominates 0 0 = true := by decide +kernel
theorem raud12_5 : m12_5.shortAudit R12_5 0 Gradient.main = true := by decide +kernel

theorem r12_5 : Certified m12_5 true rearHeaders Gradient.main half125 (m12_5.listed R12_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m12_5.complete_audit _ _ _ raud12_5) s
  · exact m12_5.fullRapid_ok n12_5 rearHeaders rfl (front_dom rdom12_5) (ranged%[5,8,10])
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


lightCard half125 F12_5 step125 12 0 4 3
noncomputable def z12_5 := front 12 step125
theorem fdom12_5 (s t : Fin 2) : n12_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix12_5 : n12_5.mixedFirst z12_5 0 0 = true := by decide +kernel
theorem lastMix12_5 : n12_5.mixedLast z12_5 0 0 = true := by decide +kernel

theorem t12_5 : Certified n12_5 false frontHeaders Gradient.main step125 (n12_5.listed F12_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n12_5.rapid_ok z12_5 frontHeaders 0 0 rfl fdom12_5 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix12_5 lastMix12_5

theorem paid125 : Earned 12 5 step125 :=
  certified_next paid124 r12_5 t12_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 12.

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



lightCard step125 R12_6 half126 12 1 4 3
noncomputable def m12_6 := front 12 step125
noncomputable def n12_6 := back 12 half126

theorem rdom12_6 : m12_6.dominates 0 0 = true := by decide +kernel
theorem raud12_6 : m12_6.shortAudit R12_6 0 Gradient.main = true := by decide +kernel

theorem r12_6 : Certified m12_6 true rearHeaders Gradient.main half126 (m12_6.listed R12_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m12_6.complete_audit _ _ _ raud12_6) s
  · exact m12_6.fullRapid_ok n12_6 rearHeaders rfl (front_dom rdom12_6) (ranged%[5,8,10])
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


lightCard half126 F12_6 step126 12 0 4 3
noncomputable def z12_6 := front 12 step126
theorem fdom12_6 (s t : Fin 2) : n12_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix12_6 : n12_6.mixedFirst z12_6 0 0 = true := by decide +kernel
theorem lastMix12_6 : n12_6.mixedLast z12_6 0 0 = true := by decide +kernel

theorem t12_6 : Certified n12_6 false frontHeaders Gradient.main step126 (n12_6.listed F12_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n12_6.rapid_ok z12_6 frontHeaders 0 0 rfl fdom12_6 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix12_6 lastMix12_6

theorem paid126 : Earned 12 6 step126 :=
  certified_next paid125 r12_6 t12_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 12.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step126 single12 joint12 12
noncomputable def batch12 : Book := ⟨single12,joint12⟩

theorem single_ok12 (c : ℕ) (hc : c < 12) :
    checkSingle 12 step126 batch12 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok12 (h : ℕ) (hh : h ≤ depth 12) :
    Draft.checkBlock 12 step126 batch12 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid12 : Valid 12 step126 batch12 :=
  Draft.validBy single_ok12 joint_ok12

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed

-- 2026-12-19, Kasimir. Paired update 2 at load 13.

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



lightCard step281 R13_2 half132 13 1 4 3
noncomputable def m13_2 := front 13 step281
noncomputable def n13_2 := back 13 half132

theorem rdom13_2 : m13_2.dominates 0 0 = true := by decide +kernel
theorem raud13_2 : m13_2.shortAudit R13_2 0 Gradient.main = true := by decide +kernel

theorem r13_2 : Certified m13_2 true rearHeaders Gradient.main half132 (m13_2.listed R13_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m13_2.complete_audit _ _ _ raud13_2) s
  · exact m13_2.fullRapid_ok n13_2 rearHeaders rfl (front_dom rdom13_2) (ranged%[5,8,10])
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


lightCard half132 F13_2 step132 13 0 4 3
noncomputable def z13_2 := front 13 step132
theorem fdom13_2 (s t : Fin 2) : n13_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix13_2 : n13_2.mixedFirst z13_2 0 0 = true := by decide +kernel
theorem lastMix13_2 : n13_2.mixedLast z13_2 0 0 = true := by decide +kernel

theorem t13_2 : Certified n13_2 false frontHeaders Gradient.main step132 (n13_2.listed F13_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n13_2.rapid_ok z13_2 frontHeaders 0 0 rfl fdom13_2 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix13_2 lastMix13_2

theorem paid132 : Earned 13 2 step132 :=
  certified_next (first_at 13 (by decide)) r13_2 t13_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 13.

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



lightCard step132 R13_3 half133 13 1 4 3
noncomputable def m13_3 := front 13 step132
noncomputable def n13_3 := back 13 half133

theorem rdom13_3 : m13_3.dominates 0 0 = true := by decide +kernel
theorem raud13_3 : m13_3.shortAudit R13_3 0 Gradient.main = true := by decide +kernel

theorem r13_3 : Certified m13_3 true rearHeaders Gradient.main half133 (m13_3.listed R13_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m13_3.complete_audit _ _ _ raud13_3) s
  · exact m13_3.fullRapid_ok n13_3 rearHeaders rfl (front_dom rdom13_3) (ranged%[5,8,10])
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


lightCard half133 F13_3 step133 13 0 4 3
noncomputable def z13_3 := front 13 step133
theorem fdom13_3 (s t : Fin 2) : n13_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix13_3 : n13_3.mixedFirst z13_3 0 0 = true := by decide +kernel
theorem lastMix13_3 : n13_3.mixedLast z13_3 0 0 = true := by decide +kernel

theorem t13_3 : Certified n13_3 false frontHeaders Gradient.main step133 (n13_3.listed F13_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n13_3.rapid_ok z13_3 frontHeaders 0 0 rfl fdom13_3 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix13_3 lastMix13_3

theorem paid133 : Earned 13 3 step133 :=
  certified_next paid132 r13_3 t13_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 13.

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



lightCard step133 R13_4 half134 13 1 4 3
noncomputable def m13_4 := front 13 step133
noncomputable def n13_4 := back 13 half134

theorem rdom13_4 : m13_4.dominates 0 0 = true := by decide +kernel
theorem raud13_4 : m13_4.shortAudit R13_4 0 Gradient.main = true := by decide +kernel

theorem r13_4 : Certified m13_4 true rearHeaders Gradient.main half134 (m13_4.listed R13_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m13_4.complete_audit _ _ _ raud13_4) s
  · exact m13_4.fullRapid_ok n13_4 rearHeaders rfl (front_dom rdom13_4) (ranged%[5,8,10])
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


lightCard half134 F13_4 step134 13 0 4 3
noncomputable def z13_4 := front 13 step134
theorem fdom13_4 (s t : Fin 2) : n13_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix13_4 : n13_4.mixedFirst z13_4 0 0 = true := by decide +kernel
theorem lastMix13_4 : n13_4.mixedLast z13_4 0 0 = true := by decide +kernel

theorem t13_4 : Certified n13_4 false frontHeaders Gradient.main step134 (n13_4.listed F13_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n13_4.rapid_ok z13_4 frontHeaders 0 0 rfl fdom13_4 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix13_4 lastMix13_4

theorem paid134 : Earned 13 4 step134 :=
  certified_next paid133 r13_4 t13_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 13.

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



lightCard step134 R13_5 half135 13 1 4 3
noncomputable def m13_5 := front 13 step134
noncomputable def n13_5 := back 13 half135

theorem rdom13_5 : m13_5.dominates 0 0 = true := by decide +kernel
theorem raud13_5 : m13_5.shortAudit R13_5 0 Gradient.main = true := by decide +kernel

theorem r13_5 : Certified m13_5 true rearHeaders Gradient.main half135 (m13_5.listed R13_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m13_5.complete_audit _ _ _ raud13_5) s
  · exact m13_5.fullRapid_ok n13_5 rearHeaders rfl (front_dom rdom13_5) (ranged%[5,8,10])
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


lightCard half135 F13_5 step135 13 0 4 3
noncomputable def z13_5 := front 13 step135
theorem fdom13_5 (s t : Fin 2) : n13_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix13_5 : n13_5.mixedFirst z13_5 0 0 = true := by decide +kernel
theorem lastMix13_5 : n13_5.mixedLast z13_5 0 0 = true := by decide +kernel

theorem t13_5 : Certified n13_5 false frontHeaders Gradient.main step135 (n13_5.listed F13_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n13_5.rapid_ok z13_5 frontHeaders 0 0 rfl fdom13_5 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix13_5 lastMix13_5

theorem paid135 : Earned 13 5 step135 :=
  certified_next paid134 r13_5 t13_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 13.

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



lightCard step135 R13_6 half136 13 1 4 3
noncomputable def m13_6 := front 13 step135
noncomputable def n13_6 := back 13 half136

theorem rdom13_6 : m13_6.dominates 0 0 = true := by decide +kernel
theorem raud13_6 : m13_6.shortAudit R13_6 0 Gradient.main = true := by decide +kernel

theorem r13_6 : Certified m13_6 true rearHeaders Gradient.main half136 (m13_6.listed R13_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m13_6.complete_audit _ _ _ raud13_6) s
  · exact m13_6.fullRapid_ok n13_6 rearHeaders rfl (front_dom rdom13_6) (ranged%[5,8,10])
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


lightCard half136 F13_6 step136 13 0 4 3
noncomputable def z13_6 := front 13 step136
theorem fdom13_6 (s t : Fin 2) : n13_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix13_6 : n13_6.mixedFirst z13_6 0 0 = true := by decide +kernel
theorem lastMix13_6 : n13_6.mixedLast z13_6 0 0 = true := by decide +kernel

theorem t13_6 : Certified n13_6 false frontHeaders Gradient.main step136 (n13_6.listed F13_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact n13_6.rapid_ok z13_6 frontHeaders 0 0 rfl fdom13_6 (ranged%[5,7,9])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix13_6 lastMix13_6

theorem paid136 : Earned 13 6 step136 :=
  certified_next paid135 r13_6 t13_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 13.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step136 single13 joint13 13
noncomputable def batch13 : Book := ⟨single13,joint13⟩

theorem single_ok13 (c : ℕ) (hc : c < 13) :
    checkSingle 13 step136 batch13 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok13 (h : ℕ) (hh : h ≤ depth 13) :
    Draft.checkBlock 13 step136 batch13 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid13 : Valid 13 step136 batch13 :=
  Draft.validBy single_ok13 joint_ok13

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
