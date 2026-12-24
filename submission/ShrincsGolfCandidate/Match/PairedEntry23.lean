import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 2 at load 23.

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


def g23_2 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step281 R23_2 half232 23 1 13 10
noncomputable def m23_2 := front 23 step281
noncomputable def n23_2 := back 23 half232

theorem rdom23_2 : m23_2.dominates 0 0 = true := by decide +kernel
theorem raud23_2 : m23_2.shortAudit R23_2 0 g23_2 = true := by decide +kernel

theorem r23_2 : Certified m23_2 true rearHeaders g23_2 half232 (m23_2.listed R23_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m23_2.complete_audit _ _ _ raud23_2) s
  · exact m23_2.fullRapid_ok n23_2 rearHeaders rfl (front_dom rdom23_2) (ranged%[7,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[8])
    exact (ranged%[8])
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


ribbonCard half232 F23_2 table23_2 step232 23 13 10
noncomputable def z23_2 := front 23 step232
noncomputable def summary23_2 := front 23 table23_2
theorem ribbon23_2 : Ribbon.check n23_2 summary23_2 = true := by decide +kernel
theorem fdom23_2 (s t : Fin 2) : n23_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix23_2 : n23_2.mixedFirst z23_2 0 0 = true := by mixK
theorem lastMix23_2 : n23_2.mixedLast z23_2 0 0 = true := by mixK

theorem t23_2 : Certified n23_2 false frontHeaders g23_2 step232 (n23_2.listed F23_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n23_2 z23_2 summary23_2 frontHeaders rfl rfl fdom23_2 ribbon23_2 (ranged%[4,7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix23_2 lastMix23_2

theorem paid232 : Earned 23 2 step232 :=
  certified_next (first_at 23 (by decide)) r23_2 t23_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 23.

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


def g23_3 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step232 R23_3 half233 23 1 13 10
noncomputable def m23_3 := front 23 step232
noncomputable def n23_3 := back 23 half233

theorem rdom23_3 : m23_3.dominates 0 0 = true := by decide +kernel
theorem raud23_3 : m23_3.shortAudit R23_3 0 g23_3 = true := by decide +kernel

theorem r23_3 : Certified m23_3 true rearHeaders g23_3 half233 (m23_3.listed R23_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m23_3.complete_audit _ _ _ raud23_3) s
  · exact m23_3.fullRapid_ok n23_3 rearHeaders rfl (front_dom rdom23_3) (ranged%[7,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[8])
    exact (ranged%[8])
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


ribbonCard half233 F23_3 table23_3 step233 23 13 10
noncomputable def z23_3 := front 23 step233
noncomputable def summary23_3 := front 23 table23_3
theorem ribbon23_3 : Ribbon.check n23_3 summary23_3 = true := by decide +kernel
theorem fdom23_3 (s t : Fin 2) : n23_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix23_3 : n23_3.mixedFirst z23_3 0 0 = true := by mixK
theorem lastMix23_3 : n23_3.mixedLast z23_3 0 0 = true := by mixK

theorem t23_3 : Certified n23_3 false frontHeaders g23_3 step233 (n23_3.listed F23_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n23_3 z23_3 summary23_3 frontHeaders rfl rfl fdom23_3 ribbon23_3 (ranged%[4,7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix23_3 lastMix23_3

theorem paid233 : Earned 23 3 step233 :=
  certified_next paid232 r23_3 t23_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 23.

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


def g23_4 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step233 R23_4 half234 23 1 13 10
noncomputable def m23_4 := front 23 step233
noncomputable def n23_4 := back 23 half234

theorem rdom23_4 : m23_4.dominates 0 0 = true := by decide +kernel
theorem raud23_4 : m23_4.shortAudit R23_4 0 g23_4 = true := by decide +kernel

theorem r23_4 : Certified m23_4 true rearHeaders g23_4 half234 (m23_4.listed R23_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m23_4.complete_audit _ _ _ raud23_4) s
  · exact m23_4.fullRapid_ok n23_4 rearHeaders rfl (front_dom rdom23_4) (ranged%[7,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[8])
    exact (ranged%[8])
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


ribbonCard half234 F23_4 table23_4 step234 23 13 10
noncomputable def z23_4 := front 23 step234
noncomputable def summary23_4 := front 23 table23_4
theorem ribbon23_4 : Ribbon.check n23_4 summary23_4 = true := by decide +kernel
theorem fdom23_4 (s t : Fin 2) : n23_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix23_4 : n23_4.mixedFirst z23_4 0 0 = true := by mixK
theorem lastMix23_4 : n23_4.mixedLast z23_4 0 0 = true := by mixK

theorem t23_4 : Certified n23_4 false frontHeaders g23_4 step234 (n23_4.listed F23_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n23_4 z23_4 summary23_4 frontHeaders rfl rfl fdom23_4 ribbon23_4 (ranged%[4,7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix23_4 lastMix23_4

theorem paid234 : Earned 23 4 step234 :=
  certified_next paid233 r23_4 t23_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 23.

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


def g23_5 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step234 R23_5 half235 23 1 13 10
noncomputable def m23_5 := front 23 step234
noncomputable def n23_5 := back 23 half235

theorem rdom23_5 : m23_5.dominates 0 0 = true := by decide +kernel
theorem raud23_5 : m23_5.shortAudit R23_5 0 g23_5 = true := by decide +kernel

theorem r23_5 : Certified m23_5 true rearHeaders g23_5 half235 (m23_5.listed R23_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m23_5.complete_audit _ _ _ raud23_5) s
  · exact m23_5.fullRapid_ok n23_5 rearHeaders rfl (front_dom rdom23_5) (ranged%[7,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[8])
    exact (ranged%[8])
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


ribbonCard half235 F23_5 table23_5 step235 23 13 10
noncomputable def z23_5 := front 23 step235
noncomputable def summary23_5 := front 23 table23_5
theorem ribbon23_5 : Ribbon.check n23_5 summary23_5 = true := by decide +kernel
theorem fdom23_5 (s t : Fin 2) : n23_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix23_5 : n23_5.mixedFirst z23_5 0 0 = true := by mixK
theorem lastMix23_5 : n23_5.mixedLast z23_5 0 0 = true := by mixK

theorem t23_5 : Certified n23_5 false frontHeaders g23_5 step235 (n23_5.listed F23_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n23_5 z23_5 summary23_5 frontHeaders rfl rfl fdom23_5 ribbon23_5 (ranged%[4,7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix23_5 lastMix23_5

theorem paid235 : Earned 23 5 step235 :=
  certified_next paid234 r23_5 t23_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 23.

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


def g23_6 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step235 R23_6 half236 23 1 13 10
noncomputable def m23_6 := front 23 step235
noncomputable def n23_6 := back 23 half236

theorem rdom23_6 : m23_6.dominates 0 0 = true := by decide +kernel
theorem raud23_6 : m23_6.shortAudit R23_6 0 g23_6 = true := by decide +kernel

theorem r23_6 : Certified m23_6 true rearHeaders g23_6 half236 (m23_6.listed R23_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m23_6.complete_audit _ _ _ raud23_6) s
  · exact m23_6.fullRapid_ok n23_6 rearHeaders rfl (front_dom rdom23_6) (ranged%[7,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[8])
    exact (ranged%[8])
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


ribbonCard half236 F23_6 table23_6 step236 23 13 10
noncomputable def z23_6 := front 23 step236
noncomputable def summary23_6 := front 23 table23_6
theorem ribbon23_6 : Ribbon.check n23_6 summary23_6 = true := by decide +kernel
theorem fdom23_6 (s t : Fin 2) : n23_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix23_6 : n23_6.mixedFirst z23_6 0 0 = true := by mixK
theorem lastMix23_6 : n23_6.mixedLast z23_6 0 0 = true := by mixK

theorem t23_6 : Certified n23_6 false frontHeaders g23_6 step236 (n23_6.listed F23_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n23_6 z23_6 summary23_6 frontHeaders rfl rfl fdom23_6 ribbon23_6 (ranged%[4,7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix23_6 lastMix23_6

theorem paid236 : Earned 23 6 step236 :=
  certified_next paid235 r23_6 t23_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 23.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step236 single23 joint23 23
noncomputable def batch23 : Book := ⟨single23,joint23⟩

theorem single_ok23 (c : ℕ) (hc : c < 23) :
    checkSingle 23 step236 batch23 c = true := by
  rw [← checkSingleF_eq]; interval_cases c <;> decide +kernel

private theorem cut_on {p : ℕ → Bool} {a n c : ℕ} (h : c < a → p c = true)
    (g : Fixed.all n (fun i => p (i+a)) = true) (e : c < a+n) : p c = true := by
  by_cases k : c < a
  · exact h k
  simpa only [show c-a+a = c by omega] using Fixed.all_true g (show c-a < n by omega)
theorem jnt23_0 : Fixed.all 4 (Draft.checkBlock 23 step236 batch23) = true := by decide +kernel
theorem jnt23_1 : Fixed.all 3 (fun i => Draft.checkBlock 23 step236 batch23 (i+4)) = true := by decide +kernel
theorem jnt23_2 : Fixed.all 1 (fun i => Draft.checkBlock 23 step236 batch23 (i+7)) = true := by decide +kernel
theorem jnt23_3 : Fixed.all 3 (fun i => Draft.checkBlock 23 step236 batch23 (i+8)) = true := by decide +kernel
theorem joint_ok23 (h : ℕ) (hh : h ≤ depth 23) :
    Draft.checkBlock 23 step236 batch23 h = true := by
  rw [depth] at hh
  exact cut_on (cut_on (cut_on (Fixed.all_true jnt23_0) jnt23_1) jnt23_2) jnt23_3 (Nat.lt_succ_of_le hh)

theorem valid23 : Valid 23 step236 batch23 :=
  Draft.validBy single_ok23 joint_ok23

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
