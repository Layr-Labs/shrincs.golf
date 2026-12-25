import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedMiddle28
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 5 at load 28.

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


def g28_5 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step284 R28_5 half285 28 1 9 7
noncomputable def m28_5 := front 28 step284
noncomputable def n28_5 := back 28 half285

theorem rdom28_5 : m28_5.dominates 0 0 = true := by decide +kernel
theorem raud28_5 : m28_5.shortAudit R28_5 0 g28_5 = true := by decide +kernel

theorem r28_5 : Certified m28_5 true rearHeaders g28_5 half285 (m28_5.listed R28_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m28_5.complete_audit _ _ _ raud28_5) s
  · exact m28_5.fullRapid_ok n28_5 rearHeaders rfl (front_dom rdom28_5) (ranged%[6,9,15,21])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7,12,21])
    exact (ranged%[7,12,21])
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


ribbonCard half285 F28_5 table28_5 step285 28 9 7
noncomputable def z28_5 := front 28 step285
noncomputable def summary28_5 := front 28 table28_5
theorem ribbon28_5 : Ribbon.check n28_5 summary28_5 = true := by decide +kernel
theorem fdom28_5 (s t : Fin 2) : n28_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_28_5_A : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 0 7 = true := part_join (b := 5) (by decide +kernel) (part_join (b := 6) (by decide +kernel) (by decide +kernel))
theorem cf_28_5_B : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 7 9 = true := by decide +kernel
theorem cf_28_5_C : part 28 false (Ribbon.bill n28_5 z28_5 summary28_5 frontHeaders) 9 29 = true := by decide +kernel
theorem firstMix28_5 : n28_5.mixedFirst z28_5 0 0 = true := by mixK
theorem lastMix28_5 : n28_5.mixedLast z28_5 0 0 = true := by mixK

theorem t28_5 : Certified n28_5 false frontHeaders g28_5 step285 (n28_5.listed F28_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n28_5 z28_5 summary28_5 frontHeaders rfl rfl fdom28_5 ribbon28_5 (scanned_parts (part_join (part_join cf_28_5_A cf_28_5_B) cf_28_5_C))
  · decide +kernel
  · exact (ranged%[9,18])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix28_5 lastMix28_5

theorem paid285 : Earned 28 5 step285 :=
  certified_next paid284 r28_5 t28_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 28.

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


def g28_6 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step285 R28_6 half286 28 1 9 7
noncomputable def m28_6 := front 28 step285
noncomputable def n28_6 := back 28 half286

theorem rdom28_6 : m28_6.dominates 0 0 = true := by decide +kernel
theorem raud28_6 : m28_6.shortAudit R28_6 0 g28_6 = true := by decide +kernel

theorem r28_6 : Certified m28_6 true rearHeaders g28_6 half286 (m28_6.listed R28_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m28_6.complete_audit _ _ _ raud28_6) s
  · exact m28_6.fullRapid_ok n28_6 rearHeaders rfl (front_dom rdom28_6) (ranged%[6,9,15,21])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[7,12,21])
    exact (ranged%[7,12,21])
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


ribbonCard half286 F28_6 table28_6 step286 28 9 7
noncomputable def z28_6 := front 28 step286
noncomputable def summary28_6 := front 28 table28_6
theorem ribbon28_6 : Ribbon.check n28_6 summary28_6 = true := by decide +kernel
theorem fdom28_6 (s t : Fin 2) : n28_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_28_6_A : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 0 7 = true := part_join (b := 5) (by decide +kernel) (part_join (b := 6) (by decide +kernel) (by decide +kernel))
theorem cf_28_6_B : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 7 9 = true := by decide +kernel
theorem cf_28_6_C : part 28 false (Ribbon.bill n28_6 z28_6 summary28_6 frontHeaders) 9 29 = true := by decide +kernel
theorem firstMix28_6 : n28_6.mixedFirst z28_6 0 0 = true := by mixK
theorem lastMix28_6 : n28_6.mixedLast z28_6 0 0 = true := by mixK

theorem t28_6 : Certified n28_6 false frontHeaders g28_6 step286 (n28_6.listed F28_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n28_6 z28_6 summary28_6 frontHeaders rfl rfl fdom28_6 ribbon28_6 (scanned_parts (part_join (part_join cf_28_6_A cf_28_6_B) cf_28_6_C))
  · decide +kernel
  · exact (ranged%[9,18])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix28_6 lastMix28_6

theorem paid286 : Earned 28 6 step286 :=
  certified_next paid285 r28_6 t28_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 28.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step286 single28 joint28 28
noncomputable def batch28 : Book := ⟨single28,joint28⟩

theorem single_ok28 (c : ℕ) (hc : c < 28) :
    checkSingle 28 step286 batch28 c = true := by
  rw [← checkSingleF_eq]; interval_cases c <;> decide +kernel

private theorem cut_on {p : ℕ → Bool} {a n c : ℕ} (h : c < a → p c = true)
    (g : Fixed.all n (fun i => p (i+a)) = true) (e : c < a+n) : p c = true := by
  by_cases k : c < a
  · exact h k
  simpa only [show c-a+a = c by omega] using Fixed.all_true g (show c-a < n by omega)
theorem jnt28_0 : Fixed.all 4 (Draft.checkBlock 28 step286 batch28) = true := by decide +kernel
theorem jnt28_1 : Fixed.all 3 (fun i => Draft.checkBlock 28 step286 batch28 (i+4)) = true := by decide +kernel
theorem jnt28_2 : Fixed.all 1 (fun i => Draft.checkBlock 28 step286 batch28 (i+7)) = true := by decide +kernel
theorem jnt28_3 : Fixed.all 2 (fun i => Draft.checkBlock 28 step286 batch28 (i+8)) = true := by decide +kernel
theorem jnt28_3b : Fixed.all 1 (fun i => Draft.checkBlock 28 step286 batch28 (i+10)) = true := by decide +kernel
theorem joint_ok28 (h : ℕ) (hh : h ≤ depth 28) :
    Draft.checkBlock 28 step286 batch28 h = true := by
  rw [depth] at hh
  exact cut_on (cut_on (cut_on (cut_on (Fixed.all_true jnt28_0) jnt28_1) jnt28_2) jnt28_3) jnt28_3b (Nat.lt_succ_of_le hh)

theorem valid28 : Valid 28 step286 batch28 :=
  Draft.validBy single_ok28 joint_ok28

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
