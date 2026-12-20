import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight

-- 2026-12-19, Kasimir. Certify the first full pair at load seven.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 28000000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders)
set_option maxRecDepth 30000

produceCard boot step71 7 0 1 1 1

theorem done71 : (firstCard 7 boot).check false frontHeaders Gradient.unit step71 := by
  apply verifyFront
  · intro f
    cases f <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem paid71 : Earned 7 1 step71 := first_earned (initial_done (by decide)) done71

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Certify the second full pair at load seven.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 28000000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders rearHeaders)
set_option maxRecDepth 30000

produceCard step71 half72 7 1 0 4 3

theorem rear72 : (front 7 step71).check true rearHeaders Gradient.main half72 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j f
    fin_cases i <;> fin_cases j <;> cases f <;> decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

produceCard half72 step72 7 0 0 4 3

theorem done72 : (back 7 half72).check false frontHeaders Gradient.main step72 := by
  apply verifyFront
  · intro f
    cases f <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  decide +kernel

theorem paid72 : Earned 7 2 step72 :=
  next_earned paid71 rear72 done72

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired layer 3 at load 7.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 28000000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders rearHeaders)
set_option maxRecDepth 30000


nextCard step72 R7_3 half73 7 1 4 3
noncomputable def m7_3 := front 7 step72
noncomputable def n7_3 := back 7 half73

theorem r7_3 : Certified m7_3 true rearHeaders Gradient.main half73 (m7_3.listed R7_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    have H : m7_3.audit R7_3 0 Gradient.main = true := by decide +kernel
    exact auditFront H s
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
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


nextCard half73 F7_3 step73 7 0 4 3
noncomputable def z7_3 := front 7 step73
theorem cf0_7_3 : part 7 false (n7_3.charges z7_3 frontHeaders 0 0) 0 8 = true := by decide +kernel

theorem firstMix7_3 : n7_3.mixedFirst z7_3 0 0 = true := by decide +kernel
theorem lastMix7_3 : n7_3.mixedLast z7_3 0 0 = true := by decide +kernel

theorem t7_3 : Certified n7_3 false frontHeaders Gradient.main step73 (n7_3.listed F7_3) := by
  refine certifyFront ?_ (scanned_parts cf0_7_3) ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    fin_cases s <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix7_3 lastMix7_3

theorem paid73 : Earned 7 3 step73 :=
  certified_next paid72 r7_3 t7_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired layer 4 at load 7.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 28000000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders rearHeaders)
set_option maxRecDepth 30000


nextCard step73 R7_4 half74 7 1 4 3
noncomputable def m7_4 := front 7 step73
noncomputable def n7_4 := back 7 half74

theorem r7_4 : Certified m7_4 true rearHeaders Gradient.main half74 (m7_4.listed R7_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    have H : m7_4.audit R7_4 0 Gradient.main = true := by decide +kernel
    exact auditFront H s
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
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


nextCard half74 F7_4 step74 7 0 4 3
noncomputable def z7_4 := front 7 step74
theorem cf0_7_4 : part 7 false (n7_4.charges z7_4 frontHeaders 0 0) 0 8 = true := by decide +kernel

theorem firstMix7_4 : n7_4.mixedFirst z7_4 0 0 = true := by decide +kernel
theorem lastMix7_4 : n7_4.mixedLast z7_4 0 0 = true := by decide +kernel

theorem t7_4 : Certified n7_4 false frontHeaders Gradient.main step74 (n7_4.listed F7_4) := by
  refine certifyFront ?_ (scanned_parts cf0_7_4) ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    fin_cases s <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix7_4 lastMix7_4

theorem paid74 : Earned 7 4 step74 :=
  certified_next paid73 r7_4 t7_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired layer 5 at load 7.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 28000000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders rearHeaders)
set_option maxRecDepth 30000


nextCard step74 R7_5 half75 7 1 4 3
noncomputable def m7_5 := front 7 step74
noncomputable def n7_5 := back 7 half75

theorem r7_5 : Certified m7_5 true rearHeaders Gradient.main half75 (m7_5.listed R7_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    have H : m7_5.audit R7_5 0 Gradient.main = true := by decide +kernel
    exact auditFront H s
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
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


nextCard half75 F7_5 step75 7 0 4 3
noncomputable def z7_5 := front 7 step75
theorem cf0_7_5 : part 7 false (n7_5.charges z7_5 frontHeaders 0 0) 0 8 = true := by decide +kernel

theorem firstMix7_5 : n7_5.mixedFirst z7_5 0 0 = true := by decide +kernel
theorem lastMix7_5 : n7_5.mixedLast z7_5 0 0 = true := by decide +kernel

theorem t7_5 : Certified n7_5 false frontHeaders Gradient.main step75 (n7_5.listed F7_5) := by
  refine certifyFront ?_ (scanned_parts cf0_7_5) ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    fin_cases s <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix7_5 lastMix7_5

theorem paid75 : Earned 7 5 step75 :=
  certified_next paid74 r7_5 t7_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired layer 6 at load 7.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 28000000
attribute [local instance 10] Classical.propDecidable

namespace Invoice.Fast
open Card
open Ranked.Strip (frontHeaders rearHeaders)
set_option maxRecDepth 30000


nextCard step75 R7_6 half76 7 1 4 3
noncomputable def m7_6 := front 7 step75
noncomputable def n7_6 := back 7 half76

theorem r7_6 : Certified m7_6 true rearHeaders Gradient.main half76 (m7_6.listed R7_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    have H : m7_6.audit R7_6 0 Gradient.main = true := by decide +kernel
    exact auditFront H s
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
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


nextCard half76 F7_6 step76 7 0 4 3
noncomputable def z7_6 := front 7 step76
theorem cf0_7_6 : part 7 false (n7_6.charges z7_6 frontHeaders 0 0) 0 8 = true := by decide +kernel

theorem firstMix7_6 : n7_6.mixedFirst z7_6 0 0 = true := by decide +kernel
theorem lastMix7_6 : n7_6.mixedLast z7_6 0 0 = true := by decide +kernel

theorem t7_6 : Certified n7_6 false frontHeaders Gradient.main step76 (n7_6.listed F7_6) := by
  refine certifyFront ?_ (scanned_parts cf0_7_6) ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    fin_cases s <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix7_6 lastMix7_6

theorem paid76 : Earned 7 6 step76 :=
  certified_next paid75 r7_6 t7_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 7.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step76 single7 joint7 7
noncomputable def batch7 : Book := ⟨single7,joint7⟩

theorem single_ok7 (c : ℕ) (hc : c < 7) :
    checkSingle 7 step76 batch7 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok7 (h : ℕ) (hh : h ≤ depth 7) :
    Draft.checkBlock 7 step76 batch7 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid7 : Valid 7 step76 batch7 :=
  Draft.validBy single_ok7 joint_ok7

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed

-- 2026-12-19, Kasimir. Paired update 2 at load 8.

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



lightCard step281 R8_2 half82 8 1 4 3
noncomputable def m8_2 := front 8 step281
noncomputable def n8_2 := back 8 half82

theorem rdom8_2 : m8_2.dominates 0 0 = true := by decide +kernel
theorem raud8_2 : m8_2.shortAudit R8_2 0 Gradient.main = true := by decide +kernel

theorem r8_2 : Certified m8_2 true rearHeaders Gradient.main half82 (m8_2.listed R8_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m8_2.complete_audit _ _ _ raud8_2) s
  · exact m8_2.fullRapid_ok n8_2 rearHeaders rfl (front_dom rdom8_2) (ranged%[5])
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


lightCard half82 F8_2 step82 8 0 4 3
noncomputable def z8_2 := front 8 step82
theorem fdom8_2 (s t : Fin 2) : n8_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix8_2 : n8_2.mixedFirst z8_2 0 0 = true := by decide +kernel
theorem lastMix8_2 : n8_2.mixedLast z8_2 0 0 = true := by decide +kernel

theorem t8_2 : Certified n8_2 false frontHeaders Gradient.main step82 (n8_2.listed F8_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n8_2.rapid_ok z8_2 frontHeaders 0 0 rfl fdom8_2 (ranged%[5])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix8_2 lastMix8_2

theorem paid82 : Earned 8 2 step82 :=
  certified_next (first_at 8 (by decide)) r8_2 t8_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 8.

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



lightCard step82 R8_3 half83 8 1 4 3
noncomputable def m8_3 := front 8 step82
noncomputable def n8_3 := back 8 half83

theorem rdom8_3 : m8_3.dominates 0 0 = true := by decide +kernel
theorem raud8_3 : m8_3.shortAudit R8_3 0 Gradient.main = true := by decide +kernel

theorem r8_3 : Certified m8_3 true rearHeaders Gradient.main half83 (m8_3.listed R8_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m8_3.complete_audit _ _ _ raud8_3) s
  · exact m8_3.fullRapid_ok n8_3 rearHeaders rfl (front_dom rdom8_3) (ranged%[5])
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


lightCard half83 F8_3 step83 8 0 4 3
noncomputable def z8_3 := front 8 step83
theorem fdom8_3 (s t : Fin 2) : n8_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix8_3 : n8_3.mixedFirst z8_3 0 0 = true := by decide +kernel
theorem lastMix8_3 : n8_3.mixedLast z8_3 0 0 = true := by decide +kernel

theorem t8_3 : Certified n8_3 false frontHeaders Gradient.main step83 (n8_3.listed F8_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n8_3.rapid_ok z8_3 frontHeaders 0 0 rfl fdom8_3 (ranged%[5])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix8_3 lastMix8_3

theorem paid83 : Earned 8 3 step83 :=
  certified_next paid82 r8_3 t8_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 8.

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



lightCard step83 R8_4 half84 8 1 4 3
noncomputable def m8_4 := front 8 step83
noncomputable def n8_4 := back 8 half84

theorem rdom8_4 : m8_4.dominates 0 0 = true := by decide +kernel
theorem raud8_4 : m8_4.shortAudit R8_4 0 Gradient.main = true := by decide +kernel

theorem r8_4 : Certified m8_4 true rearHeaders Gradient.main half84 (m8_4.listed R8_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m8_4.complete_audit _ _ _ raud8_4) s
  · exact m8_4.fullRapid_ok n8_4 rearHeaders rfl (front_dom rdom8_4) (ranged%[5])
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


lightCard half84 F8_4 step84 8 0 4 3
noncomputable def z8_4 := front 8 step84
theorem fdom8_4 (s t : Fin 2) : n8_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix8_4 : n8_4.mixedFirst z8_4 0 0 = true := by decide +kernel
theorem lastMix8_4 : n8_4.mixedLast z8_4 0 0 = true := by decide +kernel

theorem t8_4 : Certified n8_4 false frontHeaders Gradient.main step84 (n8_4.listed F8_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n8_4.rapid_ok z8_4 frontHeaders 0 0 rfl fdom8_4 (ranged%[5])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix8_4 lastMix8_4

theorem paid84 : Earned 8 4 step84 :=
  certified_next paid83 r8_4 t8_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 8.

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



lightCard step84 R8_5 half85 8 1 4 3
noncomputable def m8_5 := front 8 step84
noncomputable def n8_5 := back 8 half85

theorem rdom8_5 : m8_5.dominates 0 0 = true := by decide +kernel
theorem raud8_5 : m8_5.shortAudit R8_5 0 Gradient.main = true := by decide +kernel

theorem r8_5 : Certified m8_5 true rearHeaders Gradient.main half85 (m8_5.listed R8_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m8_5.complete_audit _ _ _ raud8_5) s
  · exact m8_5.fullRapid_ok n8_5 rearHeaders rfl (front_dom rdom8_5) (ranged%[5])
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


lightCard half85 F8_5 step85 8 0 4 3
noncomputable def z8_5 := front 8 step85
theorem fdom8_5 (s t : Fin 2) : n8_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix8_5 : n8_5.mixedFirst z8_5 0 0 = true := by decide +kernel
theorem lastMix8_5 : n8_5.mixedLast z8_5 0 0 = true := by decide +kernel

theorem t8_5 : Certified n8_5 false frontHeaders Gradient.main step85 (n8_5.listed F8_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n8_5.rapid_ok z8_5 frontHeaders 0 0 rfl fdom8_5 (ranged%[5])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix8_5 lastMix8_5

theorem paid85 : Earned 8 5 step85 :=
  certified_next paid84 r8_5 t8_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 8.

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



lightCard step85 R8_6 half86 8 1 4 3
noncomputable def m8_6 := front 8 step85
noncomputable def n8_6 := back 8 half86

theorem rdom8_6 : m8_6.dominates 0 0 = true := by decide +kernel
theorem raud8_6 : m8_6.shortAudit R8_6 0 Gradient.main = true := by decide +kernel

theorem r8_6 : Certified m8_6 true rearHeaders Gradient.main half86 (m8_6.listed R8_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m8_6.complete_audit _ _ _ raud8_6) s
  · exact m8_6.fullRapid_ok n8_6 rearHeaders rfl (front_dom rdom8_6) (ranged%[5])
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


lightCard half86 F8_6 step86 8 0 4 3
noncomputable def z8_6 := front 8 step86
theorem fdom8_6 (s t : Fin 2) : n8_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix8_6 : n8_6.mixedFirst z8_6 0 0 = true := by decide +kernel
theorem lastMix8_6 : n8_6.mixedLast z8_6 0 0 = true := by decide +kernel

theorem t8_6 : Certified n8_6 false frontHeaders Gradient.main step86 (n8_6.listed F8_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n8_6.rapid_ok z8_6 frontHeaders 0 0 rfl fdom8_6 (ranged%[5])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix8_6 lastMix8_6

theorem paid86 : Earned 8 6 step86 :=
  certified_next paid85 r8_6 t8_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 8.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step86 single8 joint8 8
noncomputable def batch8 : Book := ⟨single8,joint8⟩

theorem single_ok8 (c : ℕ) (hc : c < 8) :
    checkSingle 8 step86 batch8 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok8 (h : ℕ) (hh : h ≤ depth 8) :
    Draft.checkBlock 8 step86 batch8 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid8 : Valid 8 step86 batch8 :=
  Draft.validBy single_ok8 joint_ok8

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed

-- 2026-12-19, Kasimir. Paired update 2 at load 9.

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



lightCard step281 R9_2 half92 9 1 4 3
noncomputable def m9_2 := front 9 step281
noncomputable def n9_2 := back 9 half92

theorem rdom9_2 : m9_2.dominates 0 0 = true := by decide +kernel
theorem raud9_2 : m9_2.shortAudit R9_2 0 Gradient.main = true := by decide +kernel

theorem r9_2 : Certified m9_2 true rearHeaders Gradient.main half92 (m9_2.listed R9_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m9_2.complete_audit _ _ _ raud9_2) s
  · exact m9_2.fullRapid_ok n9_2 rearHeaders rfl (front_dom rdom9_2) (ranged%[5,9])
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


lightCard half92 F9_2 step92 9 0 4 3
noncomputable def z9_2 := front 9 step92
theorem fdom9_2 (s t : Fin 2) : n9_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix9_2 : n9_2.mixedFirst z9_2 0 0 = true := by decide +kernel
theorem lastMix9_2 : n9_2.mixedLast z9_2 0 0 = true := by decide +kernel

theorem t9_2 : Certified n9_2 false frontHeaders Gradient.main step92 (n9_2.listed F9_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n9_2.rapid_ok z9_2 frontHeaders 0 0 rfl fdom9_2 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix9_2 lastMix9_2

theorem paid92 : Earned 9 2 step92 :=
  certified_next (first_at 9 (by decide)) r9_2 t9_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 9.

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



lightCard step92 R9_3 half93 9 1 4 3
noncomputable def m9_3 := front 9 step92
noncomputable def n9_3 := back 9 half93

theorem rdom9_3 : m9_3.dominates 0 0 = true := by decide +kernel
theorem raud9_3 : m9_3.shortAudit R9_3 0 Gradient.main = true := by decide +kernel

theorem r9_3 : Certified m9_3 true rearHeaders Gradient.main half93 (m9_3.listed R9_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m9_3.complete_audit _ _ _ raud9_3) s
  · exact m9_3.fullRapid_ok n9_3 rearHeaders rfl (front_dom rdom9_3) (ranged%[5,9])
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


lightCard half93 F9_3 step93 9 0 4 3
noncomputable def z9_3 := front 9 step93
theorem fdom9_3 (s t : Fin 2) : n9_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix9_3 : n9_3.mixedFirst z9_3 0 0 = true := by decide +kernel
theorem lastMix9_3 : n9_3.mixedLast z9_3 0 0 = true := by decide +kernel

theorem t9_3 : Certified n9_3 false frontHeaders Gradient.main step93 (n9_3.listed F9_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n9_3.rapid_ok z9_3 frontHeaders 0 0 rfl fdom9_3 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix9_3 lastMix9_3

theorem paid93 : Earned 9 3 step93 :=
  certified_next paid92 r9_3 t9_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 9.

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



lightCard step93 R9_4 half94 9 1 4 3
noncomputable def m9_4 := front 9 step93
noncomputable def n9_4 := back 9 half94

theorem rdom9_4 : m9_4.dominates 0 0 = true := by decide +kernel
theorem raud9_4 : m9_4.shortAudit R9_4 0 Gradient.main = true := by decide +kernel

theorem r9_4 : Certified m9_4 true rearHeaders Gradient.main half94 (m9_4.listed R9_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m9_4.complete_audit _ _ _ raud9_4) s
  · exact m9_4.fullRapid_ok n9_4 rearHeaders rfl (front_dom rdom9_4) (ranged%[5,9])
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


lightCard half94 F9_4 step94 9 0 4 3
noncomputable def z9_4 := front 9 step94
theorem fdom9_4 (s t : Fin 2) : n9_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix9_4 : n9_4.mixedFirst z9_4 0 0 = true := by decide +kernel
theorem lastMix9_4 : n9_4.mixedLast z9_4 0 0 = true := by decide +kernel

theorem t9_4 : Certified n9_4 false frontHeaders Gradient.main step94 (n9_4.listed F9_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n9_4.rapid_ok z9_4 frontHeaders 0 0 rfl fdom9_4 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix9_4 lastMix9_4

theorem paid94 : Earned 9 4 step94 :=
  certified_next paid93 r9_4 t9_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 9.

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



lightCard step94 R9_5 half95 9 1 4 3
noncomputable def m9_5 := front 9 step94
noncomputable def n9_5 := back 9 half95

theorem rdom9_5 : m9_5.dominates 0 0 = true := by decide +kernel
theorem raud9_5 : m9_5.shortAudit R9_5 0 Gradient.main = true := by decide +kernel

theorem r9_5 : Certified m9_5 true rearHeaders Gradient.main half95 (m9_5.listed R9_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m9_5.complete_audit _ _ _ raud9_5) s
  · exact m9_5.fullRapid_ok n9_5 rearHeaders rfl (front_dom rdom9_5) (ranged%[5,9])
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


lightCard half95 F9_5 step95 9 0 4 3
noncomputable def z9_5 := front 9 step95
theorem fdom9_5 (s t : Fin 2) : n9_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix9_5 : n9_5.mixedFirst z9_5 0 0 = true := by decide +kernel
theorem lastMix9_5 : n9_5.mixedLast z9_5 0 0 = true := by decide +kernel

theorem t9_5 : Certified n9_5 false frontHeaders Gradient.main step95 (n9_5.listed F9_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n9_5.rapid_ok z9_5 frontHeaders 0 0 rfl fdom9_5 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix9_5 lastMix9_5

theorem paid95 : Earned 9 5 step95 :=
  certified_next paid94 r9_5 t9_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 9.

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



lightCard step95 R9_6 half96 9 1 4 3
noncomputable def m9_6 := front 9 step95
noncomputable def n9_6 := back 9 half96

theorem rdom9_6 : m9_6.dominates 0 0 = true := by decide +kernel
theorem raud9_6 : m9_6.shortAudit R9_6 0 Gradient.main = true := by decide +kernel

theorem r9_6 : Certified m9_6 true rearHeaders Gradient.main half96 (m9_6.listed R9_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m9_6.complete_audit _ _ _ raud9_6) s
  · exact m9_6.fullRapid_ok n9_6 rearHeaders rfl (front_dom rdom9_6) (ranged%[5,9])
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


lightCard half96 F9_6 step96 9 0 4 3
noncomputable def z9_6 := front 9 step96
theorem fdom9_6 (s t : Fin 2) : n9_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix9_6 : n9_6.mixedFirst z9_6 0 0 = true := by decide +kernel
theorem lastMix9_6 : n9_6.mixedLast z9_6 0 0 = true := by decide +kernel

theorem t9_6 : Certified n9_6 false frontHeaders Gradient.main step96 (n9_6.listed F9_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n9_6.rapid_ok z9_6 frontHeaders 0 0 rfl fdom9_6 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix9_6 lastMix9_6

theorem paid96 : Earned 9 6 step96 :=
  certified_next paid95 r9_6 t9_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 9.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step96 single9 joint9 9
noncomputable def batch9 : Book := ⟨single9,joint9⟩

theorem single_ok9 (c : ℕ) (hc : c < 9) :
    checkSingle 9 step96 batch9 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok9 (h : ℕ) (hh : h ≤ depth 9) :
    Draft.checkBlock 9 step96 batch9 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid9 : Valid 9 step96 batch9 :=
  Draft.validBy single_ok9 joint_ok9

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed

-- 2026-12-19, Kasimir. Paired update 2 at load 10.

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



lightCard step281 R10_2 half102 10 1 4 3
noncomputable def m10_2 := front 10 step281
noncomputable def n10_2 := back 10 half102

theorem rdom10_2 : m10_2.dominates 0 0 = true := by decide +kernel
theorem raud10_2 : m10_2.shortAudit R10_2 0 Gradient.main = true := by decide +kernel

theorem r10_2 : Certified m10_2 true rearHeaders Gradient.main half102 (m10_2.listed R10_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m10_2.complete_audit _ _ _ raud10_2) s
  · exact m10_2.fullRapid_ok n10_2 rearHeaders rfl (front_dom rdom10_2) (ranged%[5,9])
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


lightCard half102 F10_2 step102 10 0 4 3
noncomputable def z10_2 := front 10 step102
theorem fdom10_2 (s t : Fin 2) : n10_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix10_2 : n10_2.mixedFirst z10_2 0 0 = true := by decide +kernel
theorem lastMix10_2 : n10_2.mixedLast z10_2 0 0 = true := by decide +kernel

theorem t10_2 : Certified n10_2 false frontHeaders Gradient.main step102 (n10_2.listed F10_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n10_2.rapid_ok z10_2 frontHeaders 0 0 rfl fdom10_2 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix10_2 lastMix10_2

theorem paid102 : Earned 10 2 step102 :=
  certified_next (first_at 10 (by decide)) r10_2 t10_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 10.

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



lightCard step102 R10_3 half103 10 1 4 3
noncomputable def m10_3 := front 10 step102
noncomputable def n10_3 := back 10 half103

theorem rdom10_3 : m10_3.dominates 0 0 = true := by decide +kernel
theorem raud10_3 : m10_3.shortAudit R10_3 0 Gradient.main = true := by decide +kernel

theorem r10_3 : Certified m10_3 true rearHeaders Gradient.main half103 (m10_3.listed R10_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m10_3.complete_audit _ _ _ raud10_3) s
  · exact m10_3.fullRapid_ok n10_3 rearHeaders rfl (front_dom rdom10_3) (ranged%[5,9])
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


lightCard half103 F10_3 step103 10 0 4 3
noncomputable def z10_3 := front 10 step103
theorem fdom10_3 (s t : Fin 2) : n10_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix10_3 : n10_3.mixedFirst z10_3 0 0 = true := by decide +kernel
theorem lastMix10_3 : n10_3.mixedLast z10_3 0 0 = true := by decide +kernel

theorem t10_3 : Certified n10_3 false frontHeaders Gradient.main step103 (n10_3.listed F10_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n10_3.rapid_ok z10_3 frontHeaders 0 0 rfl fdom10_3 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix10_3 lastMix10_3

theorem paid103 : Earned 10 3 step103 :=
  certified_next paid102 r10_3 t10_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 10.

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



lightCard step103 R10_4 half104 10 1 4 3
noncomputable def m10_4 := front 10 step103
noncomputable def n10_4 := back 10 half104

theorem rdom10_4 : m10_4.dominates 0 0 = true := by decide +kernel
theorem raud10_4 : m10_4.shortAudit R10_4 0 Gradient.main = true := by decide +kernel

theorem r10_4 : Certified m10_4 true rearHeaders Gradient.main half104 (m10_4.listed R10_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m10_4.complete_audit _ _ _ raud10_4) s
  · exact m10_4.fullRapid_ok n10_4 rearHeaders rfl (front_dom rdom10_4) (ranged%[5,9])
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


lightCard half104 F10_4 step104 10 0 4 3
noncomputable def z10_4 := front 10 step104
theorem fdom10_4 (s t : Fin 2) : n10_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix10_4 : n10_4.mixedFirst z10_4 0 0 = true := by decide +kernel
theorem lastMix10_4 : n10_4.mixedLast z10_4 0 0 = true := by decide +kernel

theorem t10_4 : Certified n10_4 false frontHeaders Gradient.main step104 (n10_4.listed F10_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n10_4.rapid_ok z10_4 frontHeaders 0 0 rfl fdom10_4 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix10_4 lastMix10_4

theorem paid104 : Earned 10 4 step104 :=
  certified_next paid103 r10_4 t10_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 10.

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



lightCard step104 R10_5 half105 10 1 4 3
noncomputable def m10_5 := front 10 step104
noncomputable def n10_5 := back 10 half105

theorem rdom10_5 : m10_5.dominates 0 0 = true := by decide +kernel
theorem raud10_5 : m10_5.shortAudit R10_5 0 Gradient.main = true := by decide +kernel

theorem r10_5 : Certified m10_5 true rearHeaders Gradient.main half105 (m10_5.listed R10_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m10_5.complete_audit _ _ _ raud10_5) s
  · exact m10_5.fullRapid_ok n10_5 rearHeaders rfl (front_dom rdom10_5) (ranged%[5,9])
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


lightCard half105 F10_5 step105 10 0 4 3
noncomputable def z10_5 := front 10 step105
theorem fdom10_5 (s t : Fin 2) : n10_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix10_5 : n10_5.mixedFirst z10_5 0 0 = true := by decide +kernel
theorem lastMix10_5 : n10_5.mixedLast z10_5 0 0 = true := by decide +kernel

theorem t10_5 : Certified n10_5 false frontHeaders Gradient.main step105 (n10_5.listed F10_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n10_5.rapid_ok z10_5 frontHeaders 0 0 rfl fdom10_5 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix10_5 lastMix10_5

theorem paid105 : Earned 10 5 step105 :=
  certified_next paid104 r10_5 t10_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 10.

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



lightCard step105 R10_6 half106 10 1 4 3
noncomputable def m10_6 := front 10 step105
noncomputable def n10_6 := back 10 half106

theorem rdom10_6 : m10_6.dominates 0 0 = true := by decide +kernel
theorem raud10_6 : m10_6.shortAudit R10_6 0 Gradient.main = true := by decide +kernel

theorem r10_6 : Certified m10_6 true rearHeaders Gradient.main half106 (m10_6.listed R10_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m10_6.complete_audit _ _ _ raud10_6) s
  · exact m10_6.fullRapid_ok n10_6 rearHeaders rfl (front_dom rdom10_6) (ranged%[5,9])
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


lightCard half106 F10_6 step106 10 0 4 3
noncomputable def z10_6 := front 10 step106
theorem fdom10_6 (s t : Fin 2) : n10_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix10_6 : n10_6.mixedFirst z10_6 0 0 = true := by decide +kernel
theorem lastMix10_6 : n10_6.mixedLast z10_6 0 0 = true := by decide +kernel

theorem t10_6 : Certified n10_6 false frontHeaders Gradient.main step106 (n10_6.listed F10_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[])
    exact (ranged%[])
  · exact n10_6.rapid_ok z10_6 frontHeaders 0 0 rfl fdom10_6 (ranged%[5,9])
  · decide +kernel
  · exact (ranged%[])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix10_6 lastMix10_6

theorem paid106 : Earned 10 6 step106 :=
  certified_next paid105 r10_6 t10_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 10.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step106 single10 joint10 10
noncomputable def batch10 : Book := ⟨single10,joint10⟩

theorem single_ok10 (c : ℕ) (hc : c < 10) :
    checkSingle 10 step106 batch10 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok10 (h : ℕ) (hh : h ≤ depth 10) :
    Draft.checkBlock 10 step106 batch10 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid10 : Valid 10 step106 batch10 :=
  Draft.validBy single_ok10 joint_ok10

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
