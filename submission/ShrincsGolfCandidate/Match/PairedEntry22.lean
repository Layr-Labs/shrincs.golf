import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 2 at load 22.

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


def g22_2 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step281 R22_2 half222 22 1 13 10
noncomputable def m22_2 := front 22 step281
noncomputable def n22_2 := back 22 half222

theorem rdom22_2 : m22_2.dominates 0 0 = true := by decide +kernel
theorem raud22_2 : m22_2.shortAudit R22_2 0 g22_2 = true := by decide +kernel

theorem r22_2 : Certified m22_2 true rearHeaders g22_2 half222 (m22_2.listed R22_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m22_2.complete_audit _ _ _ raud22_2) s
  · exact m22_2.fullRapid_ok n22_2 rearHeaders rfl (front_dom rdom22_2) (ranged%[7,13])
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


ribbonCard half222 F22_2 table22_2 step222 22 13 10
noncomputable def z22_2 := front 22 step222
noncomputable def summary22_2 := front 22 table22_2
theorem ribbon22_2 : Ribbon.check n22_2 summary22_2 = true := by decide +kernel
theorem fdom22_2 (s t : Fin 2) : n22_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix22_2 : n22_2.mixedFirst z22_2 0 0 = true := by mixK
theorem lastMix22_2 : n22_2.mixedLast z22_2 0 0 = true := by mixK

theorem t22_2 : Certified n22_2 false frontHeaders g22_2 step222 (n22_2.listed F22_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n22_2 z22_2 summary22_2 frontHeaders rfl rfl fdom22_2 ribbon22_2 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix22_2 lastMix22_2

theorem paid222 : Earned 22 2 step222 :=
  certified_next (first_at 22 (by decide)) r22_2 t22_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 22.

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


def g22_3 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step222 R22_3 half223 22 1 13 10
noncomputable def m22_3 := front 22 step222
noncomputable def n22_3 := back 22 half223

theorem rdom22_3 : m22_3.dominates 0 0 = true := by decide +kernel
theorem raud22_3 : m22_3.shortAudit R22_3 0 g22_3 = true := by decide +kernel

theorem r22_3 : Certified m22_3 true rearHeaders g22_3 half223 (m22_3.listed R22_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m22_3.complete_audit _ _ _ raud22_3) s
  · exact m22_3.fullRapid_ok n22_3 rearHeaders rfl (front_dom rdom22_3) (ranged%[7,13])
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


ribbonCard half223 F22_3 table22_3 step223 22 13 10
noncomputable def z22_3 := front 22 step223
noncomputable def summary22_3 := front 22 table22_3
theorem ribbon22_3 : Ribbon.check n22_3 summary22_3 = true := by decide +kernel
theorem fdom22_3 (s t : Fin 2) : n22_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix22_3 : n22_3.mixedFirst z22_3 0 0 = true := by mixK
theorem lastMix22_3 : n22_3.mixedLast z22_3 0 0 = true := by mixK

theorem t22_3 : Certified n22_3 false frontHeaders g22_3 step223 (n22_3.listed F22_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n22_3 z22_3 summary22_3 frontHeaders rfl rfl fdom22_3 ribbon22_3 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix22_3 lastMix22_3

theorem paid223 : Earned 22 3 step223 :=
  certified_next paid222 r22_3 t22_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 22.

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


def g22_4 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step223 R22_4 half224 22 1 13 10
noncomputable def m22_4 := front 22 step223
noncomputable def n22_4 := back 22 half224

theorem rdom22_4 : m22_4.dominates 0 0 = true := by decide +kernel
theorem raud22_4 : m22_4.shortAudit R22_4 0 g22_4 = true := by decide +kernel

theorem r22_4 : Certified m22_4 true rearHeaders g22_4 half224 (m22_4.listed R22_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m22_4.complete_audit _ _ _ raud22_4) s
  · exact m22_4.fullRapid_ok n22_4 rearHeaders rfl (front_dom rdom22_4) (ranged%[7,13])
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


ribbonCard half224 F22_4 table22_4 step224 22 13 10
noncomputable def z22_4 := front 22 step224
noncomputable def summary22_4 := front 22 table22_4
theorem ribbon22_4 : Ribbon.check n22_4 summary22_4 = true := by decide +kernel
theorem fdom22_4 (s t : Fin 2) : n22_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix22_4 : n22_4.mixedFirst z22_4 0 0 = true := by mixK
theorem lastMix22_4 : n22_4.mixedLast z22_4 0 0 = true := by mixK

theorem t22_4 : Certified n22_4 false frontHeaders g22_4 step224 (n22_4.listed F22_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n22_4 z22_4 summary22_4 frontHeaders rfl rfl fdom22_4 ribbon22_4 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix22_4 lastMix22_4

theorem paid224 : Earned 22 4 step224 :=
  certified_next paid223 r22_4 t22_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 22.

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


def g22_5 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step224 R22_5 half225 22 1 13 10
noncomputable def m22_5 := front 22 step224
noncomputable def n22_5 := back 22 half225

theorem rdom22_5 : m22_5.dominates 0 0 = true := by decide +kernel
theorem raud22_5 : m22_5.shortAudit R22_5 0 g22_5 = true := by decide +kernel

theorem r22_5 : Certified m22_5 true rearHeaders g22_5 half225 (m22_5.listed R22_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m22_5.complete_audit _ _ _ raud22_5) s
  · exact m22_5.fullRapid_ok n22_5 rearHeaders rfl (front_dom rdom22_5) (ranged%[7,13])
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


ribbonCard half225 F22_5 table22_5 step225 22 13 10
noncomputable def z22_5 := front 22 step225
noncomputable def summary22_5 := front 22 table22_5
theorem ribbon22_5 : Ribbon.check n22_5 summary22_5 = true := by decide +kernel
theorem fdom22_5 (s t : Fin 2) : n22_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix22_5 : n22_5.mixedFirst z22_5 0 0 = true := by mixK
theorem lastMix22_5 : n22_5.mixedLast z22_5 0 0 = true := by mixK

theorem t22_5 : Certified n22_5 false frontHeaders g22_5 step225 (n22_5.listed F22_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n22_5 z22_5 summary22_5 frontHeaders rfl rfl fdom22_5 ribbon22_5 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix22_5 lastMix22_5

theorem paid225 : Earned 22 5 step225 :=
  certified_next paid224 r22_5 t22_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 22.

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


def g22_6 : Gradient := ⟨13,10,by decide,by decide⟩

lightCard step225 R22_6 half226 22 1 13 10
noncomputable def m22_6 := front 22 step225
noncomputable def n22_6 := back 22 half226

theorem rdom22_6 : m22_6.dominates 0 0 = true := by decide +kernel
theorem raud22_6 : m22_6.shortAudit R22_6 0 g22_6 = true := by decide +kernel

theorem r22_6 : Certified m22_6 true rearHeaders g22_6 half226 (m22_6.listed R22_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m22_6.complete_audit _ _ _ raud22_6) s
  · exact m22_6.fullRapid_ok n22_6 rearHeaders rfl (front_dom rdom22_6) (ranged%[7,13])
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


ribbonCard half226 F22_6 table22_6 step226 22 13 10
noncomputable def z22_6 := front 22 step226
noncomputable def summary22_6 := front 22 table22_6
theorem ribbon22_6 : Ribbon.check n22_6 summary22_6 = true := by decide +kernel
theorem fdom22_6 (s t : Fin 2) : n22_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix22_6 : n22_6.mixedFirst z22_6 0 0 = true := by mixK
theorem lastMix22_6 : n22_6.mixedLast z22_6 0 0 = true := by mixK

theorem t22_6 : Certified n22_6 false frontHeaders g22_6 step226 (n22_6.listed F22_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[9])
    exact (ranged%[9])
  · exact Ribbon.bill_ok n22_6 z22_6 summary22_6 frontHeaders rfl rfl fdom22_6 ribbon22_6 (ranged%[7,15])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix22_6 lastMix22_6

theorem paid226 : Earned 22 6 step226 :=
  certified_next paid225 r22_6 t22_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 22.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step226 single22 joint22 22
noncomputable def batch22 : Book := ⟨single22,joint22⟩

theorem single_ok22 (c : ℕ) (hc : c < 22) :
    checkSingle 22 step226 batch22 c = true := by
  rw [← checkSingleF_eq]; interval_cases c <;> decide +kernel

private theorem cut_on {p : ℕ → Bool} {a n c : ℕ} (h : c < a → p c = true)
    (g : Fixed.all n (fun i => p (i+a)) = true) (e : c < a+n) : p c = true := by
  by_cases k : c < a
  · exact h k
  simpa only [show c-a+a = c by omega] using Fixed.all_true g (show c-a < n by omega)
theorem jnt22_0 : Fixed.all 4 (Draft.checkBlock 22 step226 batch22) = true := by decide +kernel
theorem jnt22_1 : Fixed.all 3 (fun i => Draft.checkBlock 22 step226 batch22 (i+4)) = true := by decide +kernel
theorem jnt22_2 : Fixed.all 1 (fun i => Draft.checkBlock 22 step226 batch22 (i+7)) = true := by decide +kernel
theorem jnt22_3 : Fixed.all 3 (fun i => Draft.checkBlock 22 step226 batch22 (i+8)) = true := by decide +kernel
theorem joint_ok22 (h : ℕ) (hh : h ≤ depth 22) :
    Draft.checkBlock 22 step226 batch22 h = true := by
  rw [depth] at hh
  exact cut_on (cut_on (cut_on (Fixed.all_true jnt22_0) jnt22_1) jnt22_2) jnt22_3 (Nat.lt_succ_of_le hh)

theorem valid22 : Valid 22 step226 batch22 :=
  Draft.validBy single_ok22 joint_ok22

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
