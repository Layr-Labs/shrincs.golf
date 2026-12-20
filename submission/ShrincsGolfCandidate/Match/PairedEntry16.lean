import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight

-- 2026-12-19, Kasimir. Paired update 2 at load 16.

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



lightCard step281 R16_2 half162 16 1 4 3
noncomputable def m16_2 := front 16 step281
noncomputable def n16_2 := back 16 half162

theorem rdom16_2 : m16_2.dominates 0 0 = true := by decide +kernel
theorem raud16_2 : m16_2.shortAudit R16_2 0 Gradient.main = true := by decide +kernel

theorem r16_2 : Certified m16_2 true rearHeaders Gradient.main half162 (m16_2.listed R16_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m16_2.complete_audit _ _ _ raud16_2) s
  · exact m16_2.fullRapid_ok n16_2 rearHeaders rfl (front_dom rdom16_2) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half162 F16_2 table16_2 step162 16 4 3
noncomputable def z16_2 := front 16 step162
noncomputable def summary16_2 := front 16 table16_2
theorem ribbon16_2 : Ribbon.check n16_2 summary16_2 = true := by decide +kernel
theorem fdom16_2 (s t : Fin 2) : n16_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix16_2 : n16_2.mixedFirst z16_2 0 0 = true := by decide +kernel
theorem lastMix16_2 : n16_2.mixedLast z16_2 0 0 = true := by decide +kernel

theorem t16_2 : Certified n16_2 false frontHeaders Gradient.main step162 (n16_2.listed F16_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n16_2 z16_2 summary16_2 frontHeaders rfl rfl fdom16_2 ribbon16_2 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix16_2 lastMix16_2

theorem paid162 : Earned 16 2 step162 :=
  certified_next (first_at 16 (by decide)) r16_2 t16_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 16.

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



lightCard step162 R16_3 half163 16 1 4 3
noncomputable def m16_3 := front 16 step162
noncomputable def n16_3 := back 16 half163

theorem rdom16_3 : m16_3.dominates 0 0 = true := by decide +kernel
theorem raud16_3 : m16_3.shortAudit R16_3 0 Gradient.main = true := by decide +kernel

theorem r16_3 : Certified m16_3 true rearHeaders Gradient.main half163 (m16_3.listed R16_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m16_3.complete_audit _ _ _ raud16_3) s
  · exact m16_3.fullRapid_ok n16_3 rearHeaders rfl (front_dom rdom16_3) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half163 F16_3 table16_3 step163 16 4 3
noncomputable def z16_3 := front 16 step163
noncomputable def summary16_3 := front 16 table16_3
theorem ribbon16_3 : Ribbon.check n16_3 summary16_3 = true := by decide +kernel
theorem fdom16_3 (s t : Fin 2) : n16_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix16_3 : n16_3.mixedFirst z16_3 0 0 = true := by decide +kernel
theorem lastMix16_3 : n16_3.mixedLast z16_3 0 0 = true := by decide +kernel

theorem t16_3 : Certified n16_3 false frontHeaders Gradient.main step163 (n16_3.listed F16_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n16_3 z16_3 summary16_3 frontHeaders rfl rfl fdom16_3 ribbon16_3 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix16_3 lastMix16_3

theorem paid163 : Earned 16 3 step163 :=
  certified_next paid162 r16_3 t16_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 16.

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



lightCard step163 R16_4 half164 16 1 4 3
noncomputable def m16_4 := front 16 step163
noncomputable def n16_4 := back 16 half164

theorem rdom16_4 : m16_4.dominates 0 0 = true := by decide +kernel
theorem raud16_4 : m16_4.shortAudit R16_4 0 Gradient.main = true := by decide +kernel

theorem r16_4 : Certified m16_4 true rearHeaders Gradient.main half164 (m16_4.listed R16_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m16_4.complete_audit _ _ _ raud16_4) s
  · exact m16_4.fullRapid_ok n16_4 rearHeaders rfl (front_dom rdom16_4) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half164 F16_4 table16_4 step164 16 4 3
noncomputable def z16_4 := front 16 step164
noncomputable def summary16_4 := front 16 table16_4
theorem ribbon16_4 : Ribbon.check n16_4 summary16_4 = true := by decide +kernel
theorem fdom16_4 (s t : Fin 2) : n16_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix16_4 : n16_4.mixedFirst z16_4 0 0 = true := by decide +kernel
theorem lastMix16_4 : n16_4.mixedLast z16_4 0 0 = true := by decide +kernel

theorem t16_4 : Certified n16_4 false frontHeaders Gradient.main step164 (n16_4.listed F16_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n16_4 z16_4 summary16_4 frontHeaders rfl rfl fdom16_4 ribbon16_4 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix16_4 lastMix16_4

theorem paid164 : Earned 16 4 step164 :=
  certified_next paid163 r16_4 t16_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 16.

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



lightCard step164 R16_5 half165 16 1 4 3
noncomputable def m16_5 := front 16 step164
noncomputable def n16_5 := back 16 half165

theorem rdom16_5 : m16_5.dominates 0 0 = true := by decide +kernel
theorem raud16_5 : m16_5.shortAudit R16_5 0 Gradient.main = true := by decide +kernel

theorem r16_5 : Certified m16_5 true rearHeaders Gradient.main half165 (m16_5.listed R16_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m16_5.complete_audit _ _ _ raud16_5) s
  · exact m16_5.fullRapid_ok n16_5 rearHeaders rfl (front_dom rdom16_5) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half165 F16_5 table16_5 step165 16 4 3
noncomputable def z16_5 := front 16 step165
noncomputable def summary16_5 := front 16 table16_5
theorem ribbon16_5 : Ribbon.check n16_5 summary16_5 = true := by decide +kernel
theorem fdom16_5 (s t : Fin 2) : n16_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix16_5 : n16_5.mixedFirst z16_5 0 0 = true := by decide +kernel
theorem lastMix16_5 : n16_5.mixedLast z16_5 0 0 = true := by decide +kernel

theorem t16_5 : Certified n16_5 false frontHeaders Gradient.main step165 (n16_5.listed F16_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n16_5 z16_5 summary16_5 frontHeaders rfl rfl fdom16_5 ribbon16_5 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix16_5 lastMix16_5

theorem paid165 : Earned 16 5 step165 :=
  certified_next paid164 r16_5 t16_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 16.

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



lightCard step165 R16_6 half166 16 1 4 3
noncomputable def m16_6 := front 16 step165
noncomputable def n16_6 := back 16 half166

theorem rdom16_6 : m16_6.dominates 0 0 = true := by decide +kernel
theorem raud16_6 : m16_6.shortAudit R16_6 0 Gradient.main = true := by decide +kernel

theorem r16_6 : Certified m16_6 true rearHeaders Gradient.main half166 (m16_6.listed R16_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m16_6.complete_audit _ _ _ raud16_6) s
  · exact m16_6.fullRapid_ok n16_6 rearHeaders rfl (front_dom rdom16_6) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half166 F16_6 table16_6 step166 16 4 3
noncomputable def z16_6 := front 16 step166
noncomputable def summary16_6 := front 16 table16_6
theorem ribbon16_6 : Ribbon.check n16_6 summary16_6 = true := by decide +kernel
theorem fdom16_6 (s t : Fin 2) : n16_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix16_6 : n16_6.mixedFirst z16_6 0 0 = true := by decide +kernel
theorem lastMix16_6 : n16_6.mixedLast z16_6 0 0 = true := by decide +kernel

theorem t16_6 : Certified n16_6 false frontHeaders Gradient.main step166 (n16_6.listed F16_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n16_6 z16_6 summary16_6 frontHeaders rfl rfl fdom16_6 ribbon16_6 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix16_6 lastMix16_6

theorem paid166 : Earned 16 6 step166 :=
  certified_next paid165 r16_6 t16_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 16.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step166 single16 joint16 16
noncomputable def batch16 : Book := ⟨single16,joint16⟩

theorem single_ok16 (c : ℕ) (hc : c < 16) :
    checkSingle 16 step166 batch16 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok16 (h : ℕ) (hh : h ≤ depth 16) :
    Draft.checkBlock 16 step166 batch16 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid16 : Valid 16 step166 batch16 :=
  Draft.validBy single_ok16 joint_ok16

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed

-- 2026-12-19, Kasimir. Paired update 2 at load 17.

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



lightCard step281 R17_2 half172 17 1 4 3
noncomputable def m17_2 := front 17 step281
noncomputable def n17_2 := back 17 half172

theorem rdom17_2 : m17_2.dominates 0 0 = true := by decide +kernel
theorem raud17_2 : m17_2.shortAudit R17_2 0 Gradient.main = true := by decide +kernel

theorem r17_2 : Certified m17_2 true rearHeaders Gradient.main half172 (m17_2.listed R17_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m17_2.complete_audit _ _ _ raud17_2) s
  · exact m17_2.fullRapid_ok n17_2 rearHeaders rfl (front_dom rdom17_2) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half172 F17_2 table17_2 step172 17 4 3
noncomputable def z17_2 := front 17 step172
noncomputable def summary17_2 := front 17 table17_2
theorem ribbon17_2 : Ribbon.check n17_2 summary17_2 = true := by decide +kernel
theorem fdom17_2 (s t : Fin 2) : n17_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix17_2 : n17_2.mixedFirst z17_2 0 0 = true := by decide +kernel
theorem lastMix17_2 : n17_2.mixedLast z17_2 0 0 = true := by decide +kernel

theorem t17_2 : Certified n17_2 false frontHeaders Gradient.main step172 (n17_2.listed F17_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n17_2 z17_2 summary17_2 frontHeaders rfl rfl fdom17_2 ribbon17_2 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix17_2 lastMix17_2

theorem paid172 : Earned 17 2 step172 :=
  certified_next (first_at 17 (by decide)) r17_2 t17_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 17.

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



lightCard step172 R17_3 half173 17 1 4 3
noncomputable def m17_3 := front 17 step172
noncomputable def n17_3 := back 17 half173

theorem rdom17_3 : m17_3.dominates 0 0 = true := by decide +kernel
theorem raud17_3 : m17_3.shortAudit R17_3 0 Gradient.main = true := by decide +kernel

theorem r17_3 : Certified m17_3 true rearHeaders Gradient.main half173 (m17_3.listed R17_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m17_3.complete_audit _ _ _ raud17_3) s
  · exact m17_3.fullRapid_ok n17_3 rearHeaders rfl (front_dom rdom17_3) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half173 F17_3 table17_3 step173 17 4 3
noncomputable def z17_3 := front 17 step173
noncomputable def summary17_3 := front 17 table17_3
theorem ribbon17_3 : Ribbon.check n17_3 summary17_3 = true := by decide +kernel
theorem fdom17_3 (s t : Fin 2) : n17_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix17_3 : n17_3.mixedFirst z17_3 0 0 = true := by decide +kernel
theorem lastMix17_3 : n17_3.mixedLast z17_3 0 0 = true := by decide +kernel

theorem t17_3 : Certified n17_3 false frontHeaders Gradient.main step173 (n17_3.listed F17_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n17_3 z17_3 summary17_3 frontHeaders rfl rfl fdom17_3 ribbon17_3 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix17_3 lastMix17_3

theorem paid173 : Earned 17 3 step173 :=
  certified_next paid172 r17_3 t17_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 17.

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



lightCard step173 R17_4 half174 17 1 4 3
noncomputable def m17_4 := front 17 step173
noncomputable def n17_4 := back 17 half174

theorem rdom17_4 : m17_4.dominates 0 0 = true := by decide +kernel
theorem raud17_4 : m17_4.shortAudit R17_4 0 Gradient.main = true := by decide +kernel

theorem r17_4 : Certified m17_4 true rearHeaders Gradient.main half174 (m17_4.listed R17_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m17_4.complete_audit _ _ _ raud17_4) s
  · exact m17_4.fullRapid_ok n17_4 rearHeaders rfl (front_dom rdom17_4) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half174 F17_4 table17_4 step174 17 4 3
noncomputable def z17_4 := front 17 step174
noncomputable def summary17_4 := front 17 table17_4
theorem ribbon17_4 : Ribbon.check n17_4 summary17_4 = true := by decide +kernel
theorem fdom17_4 (s t : Fin 2) : n17_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix17_4 : n17_4.mixedFirst z17_4 0 0 = true := by decide +kernel
theorem lastMix17_4 : n17_4.mixedLast z17_4 0 0 = true := by decide +kernel

theorem t17_4 : Certified n17_4 false frontHeaders Gradient.main step174 (n17_4.listed F17_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n17_4 z17_4 summary17_4 frontHeaders rfl rfl fdom17_4 ribbon17_4 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix17_4 lastMix17_4

theorem paid174 : Earned 17 4 step174 :=
  certified_next paid173 r17_4 t17_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 17.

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



lightCard step174 R17_5 half175 17 1 4 3
noncomputable def m17_5 := front 17 step174
noncomputable def n17_5 := back 17 half175

theorem rdom17_5 : m17_5.dominates 0 0 = true := by decide +kernel
theorem raud17_5 : m17_5.shortAudit R17_5 0 Gradient.main = true := by decide +kernel

theorem r17_5 : Certified m17_5 true rearHeaders Gradient.main half175 (m17_5.listed R17_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m17_5.complete_audit _ _ _ raud17_5) s
  · exact m17_5.fullRapid_ok n17_5 rearHeaders rfl (front_dom rdom17_5) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half175 F17_5 table17_5 step175 17 4 3
noncomputable def z17_5 := front 17 step175
noncomputable def summary17_5 := front 17 table17_5
theorem ribbon17_5 : Ribbon.check n17_5 summary17_5 = true := by decide +kernel
theorem fdom17_5 (s t : Fin 2) : n17_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix17_5 : n17_5.mixedFirst z17_5 0 0 = true := by decide +kernel
theorem lastMix17_5 : n17_5.mixedLast z17_5 0 0 = true := by decide +kernel

theorem t17_5 : Certified n17_5 false frontHeaders Gradient.main step175 (n17_5.listed F17_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n17_5 z17_5 summary17_5 frontHeaders rfl rfl fdom17_5 ribbon17_5 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix17_5 lastMix17_5

theorem paid175 : Earned 17 5 step175 :=
  certified_next paid174 r17_5 t17_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 17.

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



lightCard step175 R17_6 half176 17 1 4 3
noncomputable def m17_6 := front 17 step175
noncomputable def n17_6 := back 17 half176

theorem rdom17_6 : m17_6.dominates 0 0 = true := by decide +kernel
theorem raud17_6 : m17_6.shortAudit R17_6 0 Gradient.main = true := by decide +kernel

theorem r17_6 : Certified m17_6 true rearHeaders Gradient.main half176 (m17_6.listed R17_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m17_6.complete_audit _ _ _ raud17_6) s
  · exact m17_6.fullRapid_ok n17_6 rearHeaders rfl (front_dom rdom17_6) (ranged%[4,6,8,9,13])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[5,7,9])
    exact (ranged%[5,7,9])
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


ribbonCard half176 F17_6 table17_6 step176 17 4 3
noncomputable def z17_6 := front 17 step176
noncomputable def summary17_6 := front 17 table17_6
theorem ribbon17_6 : Ribbon.check n17_6 summary17_6 = true := by decide +kernel
theorem fdom17_6 (s t : Fin 2) : n17_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix17_6 : n17_6.mixedFirst z17_6 0 0 = true := by decide +kernel
theorem lastMix17_6 : n17_6.mixedLast z17_6 0 0 = true := by decide +kernel

theorem t17_6 : Certified n17_6 false frontHeaders Gradient.main step176 (n17_6.listed F17_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[6,8])
    exact (ranged%[6,8])
  · exact Ribbon.bill_ok n17_6 z17_6 summary17_6 frontHeaders rfl rfl fdom17_6 ribbon17_6 (ranged%[5,7,8,9])
  · decide +kernel
  · exact (ranged%[7,9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix17_6 lastMix17_6

theorem paid176 : Earned 17 6 step176 :=
  certified_next paid175 r17_6 t17_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 17.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step176 single17 joint17 17
noncomputable def batch17 : Book := ⟨single17,joint17⟩

theorem single_ok17 (c : ℕ) (hc : c < 17) :
    checkSingle 17 step176 batch17 c = true := by
  interval_cases c <;> decide +kernel

theorem joint_ok17 (h : ℕ) (hh : h ≤ depth 17) :
    Draft.checkBlock 17 step176 batch17 h = true := by
  rw [depth] at hh
  interval_cases h <;> decide +kernel

theorem valid17 : Valid 17 step176 batch17 :=
  Draft.validBy single_ok17 joint_ok17

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
