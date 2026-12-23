import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedMiddle27
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Paired update 5 at load 27.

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


def g27_5 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step274 R27_5 half275 27 1 9 7
noncomputable def m27_5 := front 27 step274
noncomputable def n27_5 := back 27 half275

theorem rdom27_5 : m27_5.dominates 0 0 = true := by decide +kernel
theorem raud27_5 : m27_5.shortAudit R27_5 0 g27_5 = true := by decide +kernel

theorem r27_5 : Certified m27_5 true rearHeaders g27_5 half275 (m27_5.listed R27_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m27_5.complete_audit _ _ _ raud27_5) s
  · exact m27_5.fullRapid_ok n27_5 rearHeaders rfl (front_dom rdom27_5) (ranged%[6,9,15,21])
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


ribbonCard half275 F27_5 table27_5 step275 27 9 7
noncomputable def z27_5 := front 27 step275
noncomputable def summary27_5 := front 27 table27_5
theorem ribbon27_5 : Ribbon.check n27_5 summary27_5 = true := by decide +kernel
theorem fdom27_5 (s t : Fin 2) : n27_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_27_5_A : part 27 false (Ribbon.bill n27_5 z27_5 summary27_5 frontHeaders) 0 7 = true := part_join (b := 5) (by decide +kernel) (by decide +kernel)
theorem cf_27_5_B : part 27 false (Ribbon.bill n27_5 z27_5 summary27_5 frontHeaders) 7 9 = true := by decide +kernel
theorem cf_27_5_C : part 27 false (Ribbon.bill n27_5 z27_5 summary27_5 frontHeaders) 9 28 = true := by decide +kernel
theorem firstMix27_5 : n27_5.mixedFirst z27_5 0 0 = true := by mixK
theorem lastMix27_5 : n27_5.mixedLast z27_5 0 0 = true := by mixK

theorem t27_5 : Certified n27_5 false frontHeaders g27_5 step275 (n27_5.listed F27_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n27_5 z27_5 summary27_5 frontHeaders rfl rfl fdom27_5 ribbon27_5 (scanned_parts (part_join (part_join cf_27_5_A cf_27_5_B) cf_27_5_C))
  · decide +kernel
  · exact (ranged%[9,18])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix27_5 lastMix27_5

theorem paid275 : Earned 27 5 step275 :=
  certified_next paid274 r27_5 t27_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 27.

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


def g27_6 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step275 R27_6 half276 27 1 9 7
noncomputable def m27_6 := front 27 step275
noncomputable def n27_6 := back 27 half276

theorem rdom27_6 : m27_6.dominates 0 0 = true := by decide +kernel
theorem raud27_6 : m27_6.shortAudit R27_6 0 g27_6 = true := by decide +kernel

theorem r27_6 : Certified m27_6 true rearHeaders g27_6 half276 (m27_6.listed R27_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m27_6.complete_audit _ _ _ raud27_6) s
  · exact m27_6.fullRapid_ok n27_6 rearHeaders rfl (front_dom rdom27_6) (ranged%[6,9,15,21])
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


ribbonCard half276 F27_6 table27_6 step276 27 9 7
noncomputable def z27_6 := front 27 step276
noncomputable def summary27_6 := front 27 table27_6
theorem ribbon27_6 : Ribbon.check n27_6 summary27_6 = true := by decide +kernel
theorem fdom27_6 (s t : Fin 2) : n27_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_27_6_A : part 27 false (Ribbon.bill n27_6 z27_6 summary27_6 frontHeaders) 0 7 = true := part_join (b := 5) (by decide +kernel) (by decide +kernel)
theorem cf_27_6_B : part 27 false (Ribbon.bill n27_6 z27_6 summary27_6 frontHeaders) 7 9 = true := by decide +kernel
theorem cf_27_6_C : part 27 false (Ribbon.bill n27_6 z27_6 summary27_6 frontHeaders) 9 28 = true := by decide +kernel
theorem firstMix27_6 : n27_6.mixedFirst z27_6 0 0 = true := by mixK
theorem lastMix27_6 : n27_6.mixedLast z27_6 0 0 = true := by mixK

theorem t27_6 : Certified n27_6 false frontHeaders g27_6 step276 (n27_6.listed F27_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[7])
    exact (ranged%[7])
  · exact Ribbon.bill_ok n27_6 z27_6 summary27_6 frontHeaders rfl rfl fdom27_6 ribbon27_6 (scanned_parts (part_join (part_join cf_27_6_A cf_27_6_B) cf_27_6_C))
  · decide +kernel
  · exact (ranged%[9,18])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix27_6 lastMix27_6

theorem paid276 : Earned 27 6 step276 :=
  certified_next paid275 r27_6 t27_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 27.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step276 single27 joint27 27
noncomputable def batch27 : Book := ⟨single27,joint27⟩

theorem single_ok27 (c : ℕ) (hc : c < 27) :
    checkSingle 27 step276 batch27 c = true := by
  rw [← checkSingleF_eq]; interval_cases c <;> decide +kernel

private theorem cut_on {p : ℕ → Bool} {a n c : ℕ} (h : c < a → p c = true)
    (g : Fixed.all n (fun i => p (i+a)) = true) (e : c < a+n) : p c = true := by
  by_cases k : c < a
  · exact h k
  simpa only [show c-a+a = c by omega] using Fixed.all_true g (show c-a < n by omega)
theorem jnt27_0 : Fixed.all 4 (Draft.checkBlock 27 step276 batch27) = true := by decide +kernel
theorem jnt27_1 : Fixed.all 3 (fun i => Draft.checkBlock 27 step276 batch27 (i+4)) = true := by decide +kernel
theorem jnt27_2 : Fixed.all 1 (fun i => Draft.checkBlock 27 step276 batch27 (i+7)) = true := by decide +kernel
theorem jnt27_3 : Fixed.all 2 (fun i => Draft.checkBlock 27 step276 batch27 (i+8)) = true := by decide +kernel
theorem jnt27_3b : Fixed.all 1 (fun i => Draft.checkBlock 27 step276 batch27 (i+10)) = true := by decide +kernel
theorem joint_ok27 (h : ℕ) (hh : h ≤ depth 27) :
    Draft.checkBlock 27 step276 batch27 h = true := by
  rw [depth] at hh
  exact cut_on (cut_on (cut_on (cut_on (Fixed.all_true jnt27_0) jnt27_1) jnt27_2) jnt27_3) jnt27_3b (Nat.lt_succ_of_le hh)

theorem valid27 : Valid 27 step276 batch27 :=
  Draft.validBy single_ok27 joint_ok27

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
