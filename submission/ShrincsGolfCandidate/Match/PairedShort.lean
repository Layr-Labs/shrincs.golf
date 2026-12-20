import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight

-- 2026-12-19, Kasimir. Paired update 2 at load 5.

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



lightCard step281 R5_2 half52 5 1 4 3
noncomputable def m5_2 := front 5 step281
noncomputable def n5_2 := back 5 half52

theorem rdom5_2 : m5_2.dominates 0 0 = true := by decide +kernel
theorem raud5_2 : m5_2.shortAudit R5_2 0 Gradient.main = true := by decide +kernel

theorem r5_2 : Certified m5_2 true rearHeaders Gradient.main half52 (m5_2.listed R5_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m5_2.complete_audit _ _ _ raud5_2) s
  · exact m5_2.fullRapid_ok n5_2 rearHeaders rfl (front_dom rdom5_2) (ranged%[])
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


lightCard half52 F5_2 step52 5 0 4 3
noncomputable def z5_2 := front 5 step52
theorem fdom5_2 (s t : Fin 2) : n5_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix5_2 : n5_2.mixedFirst z5_2 0 0 = true := by decide +kernel
theorem lastMix5_2 : n5_2.mixedLast z5_2 0 0 = true := by decide +kernel

theorem t5_2 : Certified n5_2 false frontHeaders Gradient.main step52 (n5_2.listed F5_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n5_2.rapid_ok z5_2 frontHeaders 0 0 rfl fdom5_2 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix5_2 lastMix5_2

theorem paid52 : Earned 5 2 step52 :=
  certified_next (first_at 5 (by decide)) r5_2 t5_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 5.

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



lightCard step52 R5_3 half53 5 1 4 3
noncomputable def m5_3 := front 5 step52
noncomputable def n5_3 := back 5 half53

theorem rdom5_3 : m5_3.dominates 0 0 = true := by decide +kernel
theorem raud5_3 : m5_3.shortAudit R5_3 0 Gradient.main = true := by decide +kernel

theorem r5_3 : Certified m5_3 true rearHeaders Gradient.main half53 (m5_3.listed R5_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m5_3.complete_audit _ _ _ raud5_3) s
  · exact m5_3.fullRapid_ok n5_3 rearHeaders rfl (front_dom rdom5_3) (ranged%[])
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


lightCard half53 F5_3 step53 5 0 4 3
noncomputable def z5_3 := front 5 step53
theorem fdom5_3 (s t : Fin 2) : n5_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix5_3 : n5_3.mixedFirst z5_3 0 0 = true := by decide +kernel
theorem lastMix5_3 : n5_3.mixedLast z5_3 0 0 = true := by decide +kernel

theorem t5_3 : Certified n5_3 false frontHeaders Gradient.main step53 (n5_3.listed F5_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n5_3.rapid_ok z5_3 frontHeaders 0 0 rfl fdom5_3 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix5_3 lastMix5_3

theorem paid53 : Earned 5 3 step53 :=
  certified_next paid52 r5_3 t5_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 5.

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



lightCard step53 R5_4 half54 5 1 4 3
noncomputable def m5_4 := front 5 step53
noncomputable def n5_4 := back 5 half54

theorem rdom5_4 : m5_4.dominates 0 0 = true := by decide +kernel
theorem raud5_4 : m5_4.shortAudit R5_4 0 Gradient.main = true := by decide +kernel

theorem r5_4 : Certified m5_4 true rearHeaders Gradient.main half54 (m5_4.listed R5_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m5_4.complete_audit _ _ _ raud5_4) s
  · exact m5_4.fullRapid_ok n5_4 rearHeaders rfl (front_dom rdom5_4) (ranged%[])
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


lightCard half54 F5_4 step54 5 0 4 3
noncomputable def z5_4 := front 5 step54
theorem fdom5_4 (s t : Fin 2) : n5_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix5_4 : n5_4.mixedFirst z5_4 0 0 = true := by decide +kernel
theorem lastMix5_4 : n5_4.mixedLast z5_4 0 0 = true := by decide +kernel

theorem t5_4 : Certified n5_4 false frontHeaders Gradient.main step54 (n5_4.listed F5_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n5_4.rapid_ok z5_4 frontHeaders 0 0 rfl fdom5_4 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix5_4 lastMix5_4

theorem paid54 : Earned 5 4 step54 :=
  certified_next paid53 r5_4 t5_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 5.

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



lightCard step54 R5_5 half55 5 1 4 3
noncomputable def m5_5 := front 5 step54
noncomputable def n5_5 := back 5 half55

theorem rdom5_5 : m5_5.dominates 0 0 = true := by decide +kernel
theorem raud5_5 : m5_5.shortAudit R5_5 0 Gradient.main = true := by decide +kernel

theorem r5_5 : Certified m5_5 true rearHeaders Gradient.main half55 (m5_5.listed R5_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m5_5.complete_audit _ _ _ raud5_5) s
  · exact m5_5.fullRapid_ok n5_5 rearHeaders rfl (front_dom rdom5_5) (ranged%[])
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


lightCard half55 F5_5 step55 5 0 4 3
noncomputable def z5_5 := front 5 step55
theorem fdom5_5 (s t : Fin 2) : n5_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix5_5 : n5_5.mixedFirst z5_5 0 0 = true := by decide +kernel
theorem lastMix5_5 : n5_5.mixedLast z5_5 0 0 = true := by decide +kernel

theorem t5_5 : Certified n5_5 false frontHeaders Gradient.main step55 (n5_5.listed F5_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n5_5.rapid_ok z5_5 frontHeaders 0 0 rfl fdom5_5 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix5_5 lastMix5_5

theorem paid55 : Earned 5 5 step55 :=
  certified_next paid54 r5_5 t5_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 5.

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



lightCard step55 R5_6 half56 5 1 4 3
noncomputable def m5_6 := front 5 step55
noncomputable def n5_6 := back 5 half56

theorem rdom5_6 : m5_6.dominates 0 0 = true := by decide +kernel
theorem raud5_6 : m5_6.shortAudit R5_6 0 Gradient.main = true := by decide +kernel

theorem r5_6 : Certified m5_6 true rearHeaders Gradient.main half56 (m5_6.listed R5_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m5_6.complete_audit _ _ _ raud5_6) s
  · exact m5_6.fullRapid_ok n5_6 rearHeaders rfl (front_dom rdom5_6) (ranged%[])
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


lightCard half56 F5_6 step56 5 0 4 3
noncomputable def z5_6 := front 5 step56
theorem fdom5_6 (s t : Fin 2) : n5_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix5_6 : n5_6.mixedFirst z5_6 0 0 = true := by decide +kernel
theorem lastMix5_6 : n5_6.mixedLast z5_6 0 0 = true := by decide +kernel

theorem t5_6 : Certified n5_6 false frontHeaders Gradient.main step56 (n5_6.listed F5_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n5_6.rapid_ok z5_6 frontHeaders 0 0 rfl fdom5_6 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix5_6 lastMix5_6

theorem paid56 : Earned 5 6 step56 :=
  certified_next paid55 r5_6 t5_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 5.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step56 single5 joint5 5
noncomputable def batch5 : Book := ⟨single5,joint5⟩

theorem single_ok5 (c : ℕ) (hc : c < 5) :
    checkSingle 5 step56 batch5 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok5 (h : ℕ) (hh : h ≤ depth 5) :
    Draft.checkBlock 5 step56 batch5 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid5 : Valid 5 step56 batch5 :=
  Draft.validBy single_ok5 joint_ok5

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed

-- 2026-12-19, Kasimir. Paired update 2 at load 6.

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



lightCard step281 R6_2 half62 6 1 4 3
noncomputable def m6_2 := front 6 step281
noncomputable def n6_2 := back 6 half62

theorem rdom6_2 : m6_2.dominates 0 0 = true := by decide +kernel
theorem raud6_2 : m6_2.shortAudit R6_2 0 Gradient.main = true := by decide +kernel

theorem r6_2 : Certified m6_2 true rearHeaders Gradient.main half62 (m6_2.listed R6_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m6_2.complete_audit _ _ _ raud6_2) s
  · exact m6_2.fullRapid_ok n6_2 rearHeaders rfl (front_dom rdom6_2) (ranged%[])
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


lightCard half62 F6_2 step62 6 0 4 3
noncomputable def z6_2 := front 6 step62
theorem fdom6_2 (s t : Fin 2) : n6_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix6_2 : n6_2.mixedFirst z6_2 0 0 = true := by decide +kernel
theorem lastMix6_2 : n6_2.mixedLast z6_2 0 0 = true := by decide +kernel

theorem t6_2 : Certified n6_2 false frontHeaders Gradient.main step62 (n6_2.listed F6_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n6_2.rapid_ok z6_2 frontHeaders 0 0 rfl fdom6_2 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix6_2 lastMix6_2

theorem paid62 : Earned 6 2 step62 :=
  certified_next (first_at 6 (by decide)) r6_2 t6_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 6.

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



lightCard step62 R6_3 half63 6 1 4 3
noncomputable def m6_3 := front 6 step62
noncomputable def n6_3 := back 6 half63

theorem rdom6_3 : m6_3.dominates 0 0 = true := by decide +kernel
theorem raud6_3 : m6_3.shortAudit R6_3 0 Gradient.main = true := by decide +kernel

theorem r6_3 : Certified m6_3 true rearHeaders Gradient.main half63 (m6_3.listed R6_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m6_3.complete_audit _ _ _ raud6_3) s
  · exact m6_3.fullRapid_ok n6_3 rearHeaders rfl (front_dom rdom6_3) (ranged%[])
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


lightCard half63 F6_3 step63 6 0 4 3
noncomputable def z6_3 := front 6 step63
theorem fdom6_3 (s t : Fin 2) : n6_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix6_3 : n6_3.mixedFirst z6_3 0 0 = true := by decide +kernel
theorem lastMix6_3 : n6_3.mixedLast z6_3 0 0 = true := by decide +kernel

theorem t6_3 : Certified n6_3 false frontHeaders Gradient.main step63 (n6_3.listed F6_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n6_3.rapid_ok z6_3 frontHeaders 0 0 rfl fdom6_3 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix6_3 lastMix6_3

theorem paid63 : Earned 6 3 step63 :=
  certified_next paid62 r6_3 t6_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 6.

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



lightCard step63 R6_4 half64 6 1 4 3
noncomputable def m6_4 := front 6 step63
noncomputable def n6_4 := back 6 half64

theorem rdom6_4 : m6_4.dominates 0 0 = true := by decide +kernel
theorem raud6_4 : m6_4.shortAudit R6_4 0 Gradient.main = true := by decide +kernel

theorem r6_4 : Certified m6_4 true rearHeaders Gradient.main half64 (m6_4.listed R6_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m6_4.complete_audit _ _ _ raud6_4) s
  · exact m6_4.fullRapid_ok n6_4 rearHeaders rfl (front_dom rdom6_4) (ranged%[])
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


lightCard half64 F6_4 step64 6 0 4 3
noncomputable def z6_4 := front 6 step64
theorem fdom6_4 (s t : Fin 2) : n6_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix6_4 : n6_4.mixedFirst z6_4 0 0 = true := by decide +kernel
theorem lastMix6_4 : n6_4.mixedLast z6_4 0 0 = true := by decide +kernel

theorem t6_4 : Certified n6_4 false frontHeaders Gradient.main step64 (n6_4.listed F6_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n6_4.rapid_ok z6_4 frontHeaders 0 0 rfl fdom6_4 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix6_4 lastMix6_4

theorem paid64 : Earned 6 4 step64 :=
  certified_next paid63 r6_4 t6_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 6.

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



lightCard step64 R6_5 half65 6 1 4 3
noncomputable def m6_5 := front 6 step64
noncomputable def n6_5 := back 6 half65

theorem rdom6_5 : m6_5.dominates 0 0 = true := by decide +kernel
theorem raud6_5 : m6_5.shortAudit R6_5 0 Gradient.main = true := by decide +kernel

theorem r6_5 : Certified m6_5 true rearHeaders Gradient.main half65 (m6_5.listed R6_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m6_5.complete_audit _ _ _ raud6_5) s
  · exact m6_5.fullRapid_ok n6_5 rearHeaders rfl (front_dom rdom6_5) (ranged%[])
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


lightCard half65 F6_5 step65 6 0 4 3
noncomputable def z6_5 := front 6 step65
theorem fdom6_5 (s t : Fin 2) : n6_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix6_5 : n6_5.mixedFirst z6_5 0 0 = true := by decide +kernel
theorem lastMix6_5 : n6_5.mixedLast z6_5 0 0 = true := by decide +kernel

theorem t6_5 : Certified n6_5 false frontHeaders Gradient.main step65 (n6_5.listed F6_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n6_5.rapid_ok z6_5 frontHeaders 0 0 rfl fdom6_5 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix6_5 lastMix6_5

theorem paid65 : Earned 6 5 step65 :=
  certified_next paid64 r6_5 t6_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 6.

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



lightCard step65 R6_6 half66 6 1 4 3
noncomputable def m6_6 := front 6 step65
noncomputable def n6_6 := back 6 half66

theorem rdom6_6 : m6_6.dominates 0 0 = true := by decide +kernel
theorem raud6_6 : m6_6.shortAudit R6_6 0 Gradient.main = true := by decide +kernel

theorem r6_6 : Certified m6_6 true rearHeaders Gradient.main half66 (m6_6.listed R6_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m6_6.complete_audit _ _ _ raud6_6) s
  · exact m6_6.fullRapid_ok n6_6 rearHeaders rfl (front_dom rdom6_6) (ranged%[])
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


lightCard half66 F6_6 step66 6 0 4 3
noncomputable def z6_6 := front 6 step66
theorem fdom6_6 (s t : Fin 2) : n6_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix6_6 : n6_6.mixedFirst z6_6 0 0 = true := by decide +kernel
theorem lastMix6_6 : n6_6.mixedLast z6_6 0 0 = true := by decide +kernel

theorem t6_6 : Certified n6_6 false frontHeaders Gradient.main step66 (n6_6.listed F6_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n6_6.rapid_ok z6_6 frontHeaders 0 0 rfl fdom6_6 (ranged%[])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix6_6 lastMix6_6

theorem paid66 : Earned 6 6 step66 :=
  certified_next paid65 r6_6 t6_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 6.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step66 single6 joint6 6
noncomputable def batch6 : Book := ⟨single6,joint6⟩

theorem single_ok6 (c : ℕ) (hc : c < 6) :
    checkSingle 6 step66 batch6 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok6 (h : ℕ) (hh : h ≤ depth 6) :
    Draft.checkBlock 6 step66 batch6 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid6 : Valid 6 step66 batch6 :=
  Draft.validBy single_ok6 joint_ok6

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
