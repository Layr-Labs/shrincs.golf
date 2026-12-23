import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 2 at load 20.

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


def g20_2 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step281 R20_2 half202 20 1 33 25
noncomputable def m20_2 := front 20 step281
noncomputable def n20_2 := back 20 half202

theorem rdom20_2 : m20_2.dominates 0 0 = true := by decide +kernel
theorem raud20_2 : m20_2.shortAudit R20_2 0 g20_2 = true := by decide +kernel

theorem r20_2 : Certified m20_2 true rearHeaders g20_2 half202 (m20_2.listed R20_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m20_2.complete_audit _ _ _ raud20_2) s
  · exact m20_2.fullRapid_ok n20_2 rearHeaders rfl (front_dom rdom20_2) (ranged%[7,13])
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


ribbonCard half202 F20_2 table20_2 step202 20 33 25
noncomputable def z20_2 := front 20 step202
noncomputable def summary20_2 := front 20 table20_2
theorem ribbon20_2 : Ribbon.check n20_2 summary20_2 = true := by decide +kernel
theorem fdom20_2 (s t : Fin 2) : n20_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix20_2 : n20_2.mixedFirst z20_2 0 0 = true := by mixK
theorem lastMix20_2 : n20_2.mixedLast z20_2 0 0 = true := by mixK

theorem t20_2 : Certified n20_2 false frontHeaders g20_2 step202 (n20_2.listed F20_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n20_2 z20_2 summary20_2 frontHeaders rfl rfl fdom20_2 ribbon20_2 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix20_2 lastMix20_2

theorem paid202 : Earned 20 2 step202 :=
  certified_next (first_at 20 (by decide)) r20_2 t20_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 20.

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


def g20_3 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step202 R20_3 half203 20 1 33 25
noncomputable def m20_3 := front 20 step202
noncomputable def n20_3 := back 20 half203

theorem rdom20_3 : m20_3.dominates 0 0 = true := by decide +kernel
theorem raud20_3 : m20_3.shortAudit R20_3 0 g20_3 = true := by decide +kernel

theorem r20_3 : Certified m20_3 true rearHeaders g20_3 half203 (m20_3.listed R20_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m20_3.complete_audit _ _ _ raud20_3) s
  · exact m20_3.fullRapid_ok n20_3 rearHeaders rfl (front_dom rdom20_3) (ranged%[7,13])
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


ribbonCard half203 F20_3 table20_3 step203 20 33 25
noncomputable def z20_3 := front 20 step203
noncomputable def summary20_3 := front 20 table20_3
theorem ribbon20_3 : Ribbon.check n20_3 summary20_3 = true := by decide +kernel
theorem fdom20_3 (s t : Fin 2) : n20_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix20_3 : n20_3.mixedFirst z20_3 0 0 = true := by mixK
theorem lastMix20_3 : n20_3.mixedLast z20_3 0 0 = true := by mixK

theorem t20_3 : Certified n20_3 false frontHeaders g20_3 step203 (n20_3.listed F20_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n20_3 z20_3 summary20_3 frontHeaders rfl rfl fdom20_3 ribbon20_3 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix20_3 lastMix20_3

theorem paid203 : Earned 20 3 step203 :=
  certified_next paid202 r20_3 t20_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 20.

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


def g20_4 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step203 R20_4 half204 20 1 33 25
noncomputable def m20_4 := front 20 step203
noncomputable def n20_4 := back 20 half204

theorem rdom20_4 : m20_4.dominates 0 0 = true := by decide +kernel
theorem raud20_4 : m20_4.shortAudit R20_4 0 g20_4 = true := by decide +kernel

theorem r20_4 : Certified m20_4 true rearHeaders g20_4 half204 (m20_4.listed R20_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m20_4.complete_audit _ _ _ raud20_4) s
  · exact m20_4.fullRapid_ok n20_4 rearHeaders rfl (front_dom rdom20_4) (ranged%[7,13])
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


ribbonCard half204 F20_4 table20_4 step204 20 33 25
noncomputable def z20_4 := front 20 step204
noncomputable def summary20_4 := front 20 table20_4
theorem ribbon20_4 : Ribbon.check n20_4 summary20_4 = true := by decide +kernel
theorem fdom20_4 (s t : Fin 2) : n20_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix20_4 : n20_4.mixedFirst z20_4 0 0 = true := by mixK
theorem lastMix20_4 : n20_4.mixedLast z20_4 0 0 = true := by mixK

theorem t20_4 : Certified n20_4 false frontHeaders g20_4 step204 (n20_4.listed F20_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n20_4 z20_4 summary20_4 frontHeaders rfl rfl fdom20_4 ribbon20_4 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix20_4 lastMix20_4

theorem paid204 : Earned 20 4 step204 :=
  certified_next paid203 r20_4 t20_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 20.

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


def g20_5 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step204 R20_5 half205 20 1 33 25
noncomputable def m20_5 := front 20 step204
noncomputable def n20_5 := back 20 half205

theorem rdom20_5 : m20_5.dominates 0 0 = true := by decide +kernel
theorem raud20_5 : m20_5.shortAudit R20_5 0 g20_5 = true := by decide +kernel

theorem r20_5 : Certified m20_5 true rearHeaders g20_5 half205 (m20_5.listed R20_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m20_5.complete_audit _ _ _ raud20_5) s
  · exact m20_5.fullRapid_ok n20_5 rearHeaders rfl (front_dom rdom20_5) (ranged%[7,13])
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


ribbonCard half205 F20_5 table20_5 step205 20 33 25
noncomputable def z20_5 := front 20 step205
noncomputable def summary20_5 := front 20 table20_5
theorem ribbon20_5 : Ribbon.check n20_5 summary20_5 = true := by decide +kernel
theorem fdom20_5 (s t : Fin 2) : n20_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix20_5 : n20_5.mixedFirst z20_5 0 0 = true := by mixK
theorem lastMix20_5 : n20_5.mixedLast z20_5 0 0 = true := by mixK

theorem t20_5 : Certified n20_5 false frontHeaders g20_5 step205 (n20_5.listed F20_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n20_5 z20_5 summary20_5 frontHeaders rfl rfl fdom20_5 ribbon20_5 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix20_5 lastMix20_5

theorem paid205 : Earned 20 5 step205 :=
  certified_next paid204 r20_5 t20_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 20.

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


def g20_6 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step205 R20_6 half206 20 1 33 25
noncomputable def m20_6 := front 20 step205
noncomputable def n20_6 := back 20 half206

theorem rdom20_6 : m20_6.dominates 0 0 = true := by decide +kernel
theorem raud20_6 : m20_6.shortAudit R20_6 0 g20_6 = true := by decide +kernel

theorem r20_6 : Certified m20_6 true rearHeaders g20_6 half206 (m20_6.listed R20_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m20_6.complete_audit _ _ _ raud20_6) s
  · exact m20_6.fullRapid_ok n20_6 rearHeaders rfl (front_dom rdom20_6) (ranged%[7,13])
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


ribbonCard half206 F20_6 table20_6 step206 20 33 25
noncomputable def z20_6 := front 20 step206
noncomputable def summary20_6 := front 20 table20_6
theorem ribbon20_6 : Ribbon.check n20_6 summary20_6 = true := by decide +kernel
theorem fdom20_6 (s t : Fin 2) : n20_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix20_6 : n20_6.mixedFirst z20_6 0 0 = true := by mixK
theorem lastMix20_6 : n20_6.mixedLast z20_6 0 0 = true := by mixK

theorem t20_6 : Certified n20_6 false frontHeaders g20_6 step206 (n20_6.listed F20_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n20_6 z20_6 summary20_6 frontHeaders rfl rfl fdom20_6 ribbon20_6 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix20_6 lastMix20_6

theorem paid206 : Earned 20 6 step206 :=
  certified_next paid205 r20_6 t20_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 20.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step206 single20 joint20 20
noncomputable def batch20 : Book := ⟨single20,joint20⟩

theorem single_ok20 (c : ℕ) (hc : c < 20) :
    checkSingle 20 step206 batch20 c = true := by
  rw [← checkSingleF_eq]; interval_cases c <;> decide +kernel

private theorem cut_on {p : ℕ → Bool} {a n c : ℕ} (h : c < a → p c = true)
    (g : Fixed.all n (fun i => p (i+a)) = true) (e : c < a+n) : p c = true := by
  by_cases k : c < a
  · exact h k
  simpa only [show c-a+a = c by omega] using Fixed.all_true g (show c-a < n by omega)
theorem jnt20_0 : Fixed.all 4 (Draft.checkBlock 20 step206 batch20) = true := by decide +kernel
theorem jnt20_1 : Fixed.all 3 (fun i => Draft.checkBlock 20 step206 batch20 (i+4)) = true := by decide +kernel
theorem jnt20_2 : Fixed.all 1 (fun i => Draft.checkBlock 20 step206 batch20 (i+7)) = true := by decide +kernel
theorem jnt20_3 : Fixed.all 3 (fun i => Draft.checkBlock 20 step206 batch20 (i+8)) = true := by decide +kernel
theorem joint_ok20 (h : ℕ) (hh : h ≤ depth 20) :
    Draft.checkBlock 20 step206 batch20 h = true := by
  rw [depth] at hh
  exact cut_on (cut_on (cut_on (Fixed.all_true jnt20_0) jnt20_1) jnt20_2) jnt20_3 (Nat.lt_succ_of_le hh)

theorem valid20 : Valid 20 step206 batch20 :=
  Draft.validBy single_ok20 joint_ok20

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
