import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 2 at load 19.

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


def g19_2 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step281 R19_2 half192 19 1 33 25
noncomputable def m19_2 := front 19 step281
noncomputable def n19_2 := back 19 half192

theorem rdom19_2 : m19_2.dominates 0 0 = true := by decide +kernel
theorem raud19_2 : m19_2.shortAudit R19_2 0 g19_2 = true := by decide +kernel

theorem r19_2 : Certified m19_2 true rearHeaders g19_2 half192 (m19_2.listed R19_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m19_2.complete_audit _ _ _ raud19_2) s
  · exact m19_2.fullRapid_ok n19_2 rearHeaders rfl (front_dom rdom19_2) (ranged%[8])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[9])
    exact (ranged%[9])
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


ribbonCard half192 F19_2 table19_2 step192 19 33 25
noncomputable def z19_2 := front 19 step192
noncomputable def summary19_2 := front 19 table19_2
theorem ribbon19_2 : Ribbon.check n19_2 summary19_2 = true := by decide +kernel
theorem fdom19_2 (s t : Fin 2) : n19_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix19_2 : n19_2.mixedFirst z19_2 0 0 = true := by mixK
theorem lastMix19_2 : n19_2.mixedLast z19_2 0 0 = true := by mixK

theorem t19_2 : Certified n19_2 false frontHeaders g19_2 step192 (n19_2.listed F19_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[8])
    exact (ranged%[8])
  · exact Ribbon.bill_ok n19_2 z19_2 summary19_2 frontHeaders rfl rfl fdom19_2 ribbon19_2 (ranged%[8])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix19_2 lastMix19_2

theorem paid192 : Earned 19 2 step192 :=
  certified_next (first_at 19 (by decide)) r19_2 t19_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 19.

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


def g19_3 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step192 R19_3 half193 19 1 33 25
noncomputable def m19_3 := front 19 step192
noncomputable def n19_3 := back 19 half193

theorem rdom19_3 : m19_3.dominates 0 0 = true := by decide +kernel
theorem raud19_3 : m19_3.shortAudit R19_3 0 g19_3 = true := by decide +kernel

theorem r19_3 : Certified m19_3 true rearHeaders g19_3 half193 (m19_3.listed R19_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m19_3.complete_audit _ _ _ raud19_3) s
  · exact m19_3.fullRapid_ok n19_3 rearHeaders rfl (front_dom rdom19_3) (ranged%[8])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[9])
    exact (ranged%[9])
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


ribbonCard half193 F19_3 table19_3 step193 19 33 25
noncomputable def z19_3 := front 19 step193
noncomputable def summary19_3 := front 19 table19_3
theorem ribbon19_3 : Ribbon.check n19_3 summary19_3 = true := by decide +kernel
theorem fdom19_3 (s t : Fin 2) : n19_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix19_3 : n19_3.mixedFirst z19_3 0 0 = true := by mixK
theorem lastMix19_3 : n19_3.mixedLast z19_3 0 0 = true := by mixK

theorem t19_3 : Certified n19_3 false frontHeaders g19_3 step193 (n19_3.listed F19_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[8])
    exact (ranged%[8])
  · exact Ribbon.bill_ok n19_3 z19_3 summary19_3 frontHeaders rfl rfl fdom19_3 ribbon19_3 (ranged%[8])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix19_3 lastMix19_3

theorem paid193 : Earned 19 3 step193 :=
  certified_next paid192 r19_3 t19_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 19.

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


def g19_4 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step193 R19_4 half194 19 1 33 25
noncomputable def m19_4 := front 19 step193
noncomputable def n19_4 := back 19 half194

theorem rdom19_4 : m19_4.dominates 0 0 = true := by decide +kernel
theorem raud19_4 : m19_4.shortAudit R19_4 0 g19_4 = true := by decide +kernel

theorem r19_4 : Certified m19_4 true rearHeaders g19_4 half194 (m19_4.listed R19_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m19_4.complete_audit _ _ _ raud19_4) s
  · exact m19_4.fullRapid_ok n19_4 rearHeaders rfl (front_dom rdom19_4) (ranged%[8])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[9])
    exact (ranged%[9])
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


ribbonCard half194 F19_4 table19_4 step194 19 33 25
noncomputable def z19_4 := front 19 step194
noncomputable def summary19_4 := front 19 table19_4
theorem ribbon19_4 : Ribbon.check n19_4 summary19_4 = true := by decide +kernel
theorem fdom19_4 (s t : Fin 2) : n19_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix19_4 : n19_4.mixedFirst z19_4 0 0 = true := by mixK
theorem lastMix19_4 : n19_4.mixedLast z19_4 0 0 = true := by mixK

theorem t19_4 : Certified n19_4 false frontHeaders g19_4 step194 (n19_4.listed F19_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[8])
    exact (ranged%[8])
  · exact Ribbon.bill_ok n19_4 z19_4 summary19_4 frontHeaders rfl rfl fdom19_4 ribbon19_4 (ranged%[8])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix19_4 lastMix19_4

theorem paid194 : Earned 19 4 step194 :=
  certified_next paid193 r19_4 t19_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 19.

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


def g19_5 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step194 R19_5 half195 19 1 33 25
noncomputable def m19_5 := front 19 step194
noncomputable def n19_5 := back 19 half195

theorem rdom19_5 : m19_5.dominates 0 0 = true := by decide +kernel
theorem raud19_5 : m19_5.shortAudit R19_5 0 g19_5 = true := by decide +kernel

theorem r19_5 : Certified m19_5 true rearHeaders g19_5 half195 (m19_5.listed R19_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m19_5.complete_audit _ _ _ raud19_5) s
  · exact m19_5.fullRapid_ok n19_5 rearHeaders rfl (front_dom rdom19_5) (ranged%[8])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[9])
    exact (ranged%[9])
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


ribbonCard half195 F19_5 table19_5 step195 19 33 25
noncomputable def z19_5 := front 19 step195
noncomputable def summary19_5 := front 19 table19_5
theorem ribbon19_5 : Ribbon.check n19_5 summary19_5 = true := by decide +kernel
theorem fdom19_5 (s t : Fin 2) : n19_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix19_5 : n19_5.mixedFirst z19_5 0 0 = true := by mixK
theorem lastMix19_5 : n19_5.mixedLast z19_5 0 0 = true := by mixK

theorem t19_5 : Certified n19_5 false frontHeaders g19_5 step195 (n19_5.listed F19_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[8])
    exact (ranged%[8])
  · exact Ribbon.bill_ok n19_5 z19_5 summary19_5 frontHeaders rfl rfl fdom19_5 ribbon19_5 (ranged%[8])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix19_5 lastMix19_5

theorem paid195 : Earned 19 5 step195 :=
  certified_next paid194 r19_5 t19_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 19.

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


def g19_6 : Gradient := ⟨33,25,by decide,by decide⟩

lightCard step195 R19_6 half196 19 1 33 25
noncomputable def m19_6 := front 19 step195
noncomputable def n19_6 := back 19 half196

theorem rdom19_6 : m19_6.dominates 0 0 = true := by decide +kernel
theorem raud19_6 : m19_6.shortAudit R19_6 0 g19_6 = true := by decide +kernel

theorem r19_6 : Certified m19_6 true rearHeaders g19_6 half196 (m19_6.listed R19_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m19_6.complete_audit _ _ _ raud19_6) s
  · exact m19_6.fullRapid_ok n19_6 rearHeaders rfl (front_dom rdom19_6) (ranged%[8])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[9])
    exact (ranged%[9])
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


ribbonCard half196 F19_6 table19_6 step196 19 33 25
noncomputable def z19_6 := front 19 step196
noncomputable def summary19_6 := front 19 table19_6
theorem ribbon19_6 : Ribbon.check n19_6 summary19_6 = true := by decide +kernel
theorem fdom19_6 (s t : Fin 2) : n19_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix19_6 : n19_6.mixedFirst z19_6 0 0 = true := by mixK
theorem lastMix19_6 : n19_6.mixedLast z19_6 0 0 = true := by mixK

theorem t19_6 : Certified n19_6 false frontHeaders g19_6 step196 (n19_6.listed F19_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[8])
    exact (ranged%[8])
  · exact Ribbon.bill_ok n19_6 z19_6 summary19_6 frontHeaders rfl rfl fdom19_6 ribbon19_6 (ranged%[8])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix19_6 lastMix19_6

theorem paid196 : Earned 19 6 step196 :=
  certified_next paid195 r19_6 t19_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 19.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step196 single19 joint19 19
noncomputable def batch19 : Book := ⟨single19,joint19⟩

theorem single_ok19 (c : ℕ) (hc : c < 19) :
    checkSingle 19 step196 batch19 c = true := by
  rw [← checkSingleF_eq]; interval_cases c <;> decide +kernel

private theorem cut_on {p : ℕ → Bool} {a n c : ℕ} (h : c < a → p c = true)
    (g : Fixed.all n (fun i => p (i+a)) = true) (e : c < a+n) : p c = true := by
  by_cases k : c < a
  · exact h k
  simpa only [show c-a+a = c by omega] using Fixed.all_true g (show c-a < n by omega)
theorem jnt19_0 : Fixed.all 4 (Draft.checkBlock 19 step196 batch19) = true := by decide +kernel
theorem jnt19_1 : Fixed.all 3 (fun i => Draft.checkBlock 19 step196 batch19 (i+4)) = true := by decide +kernel
theorem jnt19_2 : Fixed.all 1 (fun i => Draft.checkBlock 19 step196 batch19 (i+7)) = true := by decide +kernel
theorem jnt19_3 : Fixed.all 3 (fun i => Draft.checkBlock 19 step196 batch19 (i+8)) = true := by decide +kernel
theorem joint_ok19 (h : ℕ) (hh : h ≤ depth 19) :
    Draft.checkBlock 19 step196 batch19 h = true := by
  rw [depth] at hh
  exact cut_on (cut_on (cut_on (Fixed.all_true jnt19_0) jnt19_1) jnt19_2) jnt19_3 (Nat.lt_succ_of_le hh)

theorem valid19 : Valid 19 step196 batch19 :=
  Draft.validBy single_ok19 joint_ok19

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
