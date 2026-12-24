import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 2 at load 21.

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


def g21_2 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step281 R21_2 half212 21 1 33 25
noncomputable def m21_2 := front 21 step281
noncomputable def n21_2 := back 21 half212

theorem rdom21_2 : m21_2.dominates 0 0 = true := by decide +kernel
theorem raud21_2 : m21_2.shortAudit R21_2 0 g21_2 = true := by decide +kernel

theorem r21_2 : Certified m21_2 true rearHeaders g21_2 half212 (m21_2.listed R21_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m21_2.complete_audit _ _ _ raud21_2) s
  · exact m21_2.fullRapid_ok n21_2 rearHeaders rfl (front_dom rdom21_2) (ranged%[7,13])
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


ribbonCard half212 F21_2 table21_2 step212 21 33 25
noncomputable def z21_2 := front 21 step212
noncomputable def summary21_2 := front 21 table21_2
theorem ribbon21_2 : Ribbon.check n21_2 summary21_2 = true := by decide +kernel
theorem fdom21_2 (s t : Fin 2) : n21_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix21_2 : n21_2.mixedFirst z21_2 0 0 = true := by mixK
theorem lastMix21_2 : n21_2.mixedLast z21_2 0 0 = true := by mixK

theorem t21_2 : Certified n21_2 false frontHeaders g21_2 step212 (n21_2.listed F21_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n21_2 z21_2 summary21_2 frontHeaders rfl rfl fdom21_2 ribbon21_2 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix21_2 lastMix21_2

theorem paid212 : Earned 21 2 step212 :=
  certified_next (first_at 21 (by decide)) r21_2 t21_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 21.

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


def g21_3 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step212 R21_3 half213 21 1 33 25
noncomputable def m21_3 := front 21 step212
noncomputable def n21_3 := back 21 half213

theorem rdom21_3 : m21_3.dominates 0 0 = true := by decide +kernel
theorem raud21_3 : m21_3.shortAudit R21_3 0 g21_3 = true := by decide +kernel

theorem r21_3 : Certified m21_3 true rearHeaders g21_3 half213 (m21_3.listed R21_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m21_3.complete_audit _ _ _ raud21_3) s
  · exact m21_3.fullRapid_ok n21_3 rearHeaders rfl (front_dom rdom21_3) (ranged%[7,13])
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


ribbonCard half213 F21_3 table21_3 step213 21 33 25
noncomputable def z21_3 := front 21 step213
noncomputable def summary21_3 := front 21 table21_3
theorem ribbon21_3 : Ribbon.check n21_3 summary21_3 = true := by decide +kernel
theorem fdom21_3 (s t : Fin 2) : n21_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix21_3 : n21_3.mixedFirst z21_3 0 0 = true := by mixK
theorem lastMix21_3 : n21_3.mixedLast z21_3 0 0 = true := by mixK

theorem t21_3 : Certified n21_3 false frontHeaders g21_3 step213 (n21_3.listed F21_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n21_3 z21_3 summary21_3 frontHeaders rfl rfl fdom21_3 ribbon21_3 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix21_3 lastMix21_3

theorem paid213 : Earned 21 3 step213 :=
  certified_next paid212 r21_3 t21_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 21.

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


def g21_4 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step213 R21_4 half214 21 1 33 25
noncomputable def m21_4 := front 21 step213
noncomputable def n21_4 := back 21 half214

theorem rdom21_4 : m21_4.dominates 0 0 = true := by decide +kernel
theorem raud21_4 : m21_4.shortAudit R21_4 0 g21_4 = true := by decide +kernel

theorem r21_4 : Certified m21_4 true rearHeaders g21_4 half214 (m21_4.listed R21_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m21_4.complete_audit _ _ _ raud21_4) s
  · exact m21_4.fullRapid_ok n21_4 rearHeaders rfl (front_dom rdom21_4) (ranged%[7,13])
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


ribbonCard half214 F21_4 table21_4 step214 21 33 25
noncomputable def z21_4 := front 21 step214
noncomputable def summary21_4 := front 21 table21_4
theorem ribbon21_4 : Ribbon.check n21_4 summary21_4 = true := by decide +kernel
theorem fdom21_4 (s t : Fin 2) : n21_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix21_4 : n21_4.mixedFirst z21_4 0 0 = true := by mixK
theorem lastMix21_4 : n21_4.mixedLast z21_4 0 0 = true := by mixK

theorem t21_4 : Certified n21_4 false frontHeaders g21_4 step214 (n21_4.listed F21_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n21_4 z21_4 summary21_4 frontHeaders rfl rfl fdom21_4 ribbon21_4 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix21_4 lastMix21_4

theorem paid214 : Earned 21 4 step214 :=
  certified_next paid213 r21_4 t21_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 21.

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


def g21_5 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step214 R21_5 half215 21 1 33 25
noncomputable def m21_5 := front 21 step214
noncomputable def n21_5 := back 21 half215

theorem rdom21_5 : m21_5.dominates 0 0 = true := by decide +kernel
theorem raud21_5 : m21_5.shortAudit R21_5 0 g21_5 = true := by decide +kernel

theorem r21_5 : Certified m21_5 true rearHeaders g21_5 half215 (m21_5.listed R21_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m21_5.complete_audit _ _ _ raud21_5) s
  · exact m21_5.fullRapid_ok n21_5 rearHeaders rfl (front_dom rdom21_5) (ranged%[7,13])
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


ribbonCard half215 F21_5 table21_5 step215 21 33 25
noncomputable def z21_5 := front 21 step215
noncomputable def summary21_5 := front 21 table21_5
theorem ribbon21_5 : Ribbon.check n21_5 summary21_5 = true := by decide +kernel
theorem fdom21_5 (s t : Fin 2) : n21_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix21_5 : n21_5.mixedFirst z21_5 0 0 = true := by mixK
theorem lastMix21_5 : n21_5.mixedLast z21_5 0 0 = true := by mixK

theorem t21_5 : Certified n21_5 false frontHeaders g21_5 step215 (n21_5.listed F21_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n21_5 z21_5 summary21_5 frontHeaders rfl rfl fdom21_5 ribbon21_5 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix21_5 lastMix21_5

theorem paid215 : Earned 21 5 step215 :=
  certified_next paid214 r21_5 t21_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 21.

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


def g21_6 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step215 R21_6 half216 21 1 33 25
noncomputable def m21_6 := front 21 step215
noncomputable def n21_6 := back 21 half216

theorem rdom21_6 : m21_6.dominates 0 0 = true := by decide +kernel
theorem raud21_6 : m21_6.shortAudit R21_6 0 g21_6 = true := by decide +kernel

theorem r21_6 : Certified m21_6 true rearHeaders g21_6 half216 (m21_6.listed R21_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m21_6.complete_audit _ _ _ raud21_6) s
  · exact m21_6.fullRapid_ok n21_6 rearHeaders rfl (front_dom rdom21_6) (ranged%[7,13])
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


ribbonCard half216 F21_6 table21_6 step216 21 33 25
noncomputable def z21_6 := front 21 step216
noncomputable def summary21_6 := front 21 table21_6
theorem ribbon21_6 : Ribbon.check n21_6 summary21_6 = true := by decide +kernel
theorem fdom21_6 (s t : Fin 2) : n21_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix21_6 : n21_6.mixedFirst z21_6 0 0 = true := by mixK
theorem lastMix21_6 : n21_6.mixedLast z21_6 0 0 = true := by mixK

theorem t21_6 : Certified n21_6 false frontHeaders g21_6 step216 (n21_6.listed F21_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n21_6 z21_6 summary21_6 frontHeaders rfl rfl fdom21_6 ribbon21_6 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix21_6 lastMix21_6

theorem paid216 : Earned 21 6 step216 :=
  certified_next paid215 r21_6 t21_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 21.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step216 single21 joint21 21
noncomputable def batch21 : Book := ⟨single21,joint21⟩

theorem single_ok21 (c : ℕ) (hc : c < 21) :
    checkSingle 21 step216 batch21 c = true := by
  rw [← checkSingleF_eq]; interval_cases c <;> decide +kernel

private theorem cut_on {p : ℕ → Bool} {a n c : ℕ} (h : c < a → p c = true)
    (g : Fixed.all n (fun i => p (i+a)) = true) (e : c < a+n) : p c = true := by
  by_cases k : c < a
  · exact h k
  simpa only [show c-a+a = c by omega] using Fixed.all_true g (show c-a < n by omega)
theorem jnt21_0 : Fixed.all 4 (Draft.checkBlock 21 step216 batch21) = true := by decide +kernel
theorem jnt21_1 : Fixed.all 3 (fun i => Draft.checkBlock 21 step216 batch21 (i+4)) = true := by decide +kernel
theorem jnt21_2 : Fixed.all 1 (fun i => Draft.checkBlock 21 step216 batch21 (i+7)) = true := by decide +kernel
theorem jnt21_3 : Fixed.all 3 (fun i => Draft.checkBlock 21 step216 batch21 (i+8)) = true := by decide +kernel
theorem joint_ok21 (h : ℕ) (hh : h ≤ depth 21) :
    Draft.checkBlock 21 step216 batch21 h = true := by
  rw [depth] at hh
  exact cut_on (cut_on (cut_on (Fixed.all_true jnt21_0) jnt21_1) jnt21_2) jnt21_3 (Nat.lt_succ_of_le hh)

theorem valid21 : Valid 21 step216 batch21 :=
  Draft.validBy single_ok21 joint_ok21

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
