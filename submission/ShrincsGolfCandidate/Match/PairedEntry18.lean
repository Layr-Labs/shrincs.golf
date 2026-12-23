import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. First pair at load eighteen.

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

produceCard boot step181 18 0 1 1 1
noncomputable def M18 := firstCard 18 boot
noncomputable def N18 := front 18 step181

theorem C0_18 : part 18 false (M18.charges N18 frontHeaders 0 0) 0 9 = true := by decide +kernel
theorem C1_18 : part 18 false (M18.charges N18 frontHeaders 0 0) 9 19 = true := by decide +kernel
theorem J_18 : M18.parallel N18 frontHeaders 0 0 = true := by decide +kernel
theorem A_18 : M18.costFar [] Gradient.unit N18 0 = true := by decide +kernel
theorem B_18 : N18.testRise 0 = true := by decide +kernel
theorem D_18 : N18.testEmpty 0 = true := by decide +kernel
theorem E_18 : M18.paidPairs N18 0 0 = true := by decide +kernel

theorem paid181 : Earned 18 1 step181 := by
  refine certified_first (initial_done (by decide)) (P := M18.listed []) ?_
  refine certifyFront (M := M18) (W := []) (fun s => M18.first_reserve [] s rfl)
    (scanned_parts (part_join C0_18 C1_18)) J_18 A_18 B_18 D_18 ?_
  rw [← paidPairs_eq]
  exact E_18

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Second rear card at load eighteen.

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


produceReserve step181 R18_2 18 0 4 3
produceMixed step181 half182 18 1 4 3
noncomputable def m18_2 := front 18 step181
noncomputable def n18_2 := back 18 half182

theorem r18_2 : Certified m18_2 true rearHeaders Gradient.main half182 (m18_2.listed R18_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    have H : m18_2.audit R18_2 0 Gradient.main = true := by decide +kernel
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

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Second front card at load eighteen.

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


nextCard half182 F18_2 step182 18 0 4 3
noncomputable def z18_2 := front 18 step182
theorem cf0_18_2 : part 18 false (n18_2.charges z18_2 frontHeaders 0 0) 0 9 = true := by decide +kernel
theorem cf1_18_2 : part 18 false (n18_2.charges z18_2 frontHeaders 0 0) 9 19 = true := by decide +kernel

theorem firstMix18_2 : n18_2.mixedFirst z18_2 0 0 = true := by mixK
theorem lastMix18_2 : n18_2.mixedLast z18_2 0 0 = true := by mixK

theorem t18_2 : Certified n18_2 false frontHeaders Gradient.main step182 (n18_2.listed F18_2) := by
  refine certifyFront ?_ (scanned_parts (part_join cf0_18_2 cf1_18_2)) ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    fin_cases s <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix18_2 lastMix18_2

theorem paid182 : Earned 18 2 step182 :=
  certified_next paid181 r18_2 t18_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 18.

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



lightCard step182 R18_3 half183 18 1 4 3
noncomputable def m18_3 := front 18 step182
noncomputable def n18_3 := back 18 half183

theorem rdom18_3 : m18_3.dominates 0 0 = true := by decide +kernel
theorem raud18_3 : m18_3.shortAudit R18_3 0 Gradient.main = true := by decide +kernel

theorem r18_3 : Certified m18_3 true rearHeaders Gradient.main half183 (m18_3.listed R18_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m18_3.complete_audit _ _ _ raud18_3) s
  · exact m18_3.fullRapid_ok n18_3 rearHeaders rfl (front_dom rdom18_3) (ranged%[8])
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


ribbonCard half183 F18_3 table18_3 step183 18 4 3
noncomputable def z18_3 := front 18 step183
noncomputable def summary18_3 := front 18 table18_3
theorem ribbon18_3 : Ribbon.check n18_3 summary18_3 = true := by decide +kernel
theorem fdom18_3 (s t : Fin 2) : n18_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix18_3 : n18_3.mixedFirst z18_3 0 0 = true := by mixK
theorem lastMix18_3 : n18_3.mixedLast z18_3 0 0 = true := by mixK

theorem t18_3 : Certified n18_3 false frontHeaders Gradient.main step183 (n18_3.listed F18_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[8])
    exact (ranged%[8])
  · exact Ribbon.bill_ok n18_3 z18_3 summary18_3 frontHeaders rfl rfl fdom18_3 ribbon18_3 (ranged%[8])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix18_3 lastMix18_3

theorem paid183 : Earned 18 3 step183 :=
  certified_next paid182 r18_3 t18_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 18.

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



lightCard step183 R18_4 half184 18 1 4 3
noncomputable def m18_4 := front 18 step183
noncomputable def n18_4 := back 18 half184

theorem rdom18_4 : m18_4.dominates 0 0 = true := by decide +kernel
theorem raud18_4 : m18_4.shortAudit R18_4 0 Gradient.main = true := by decide +kernel

theorem r18_4 : Certified m18_4 true rearHeaders Gradient.main half184 (m18_4.listed R18_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m18_4.complete_audit _ _ _ raud18_4) s
  · exact m18_4.fullRapid_ok n18_4 rearHeaders rfl (front_dom rdom18_4) (ranged%[8])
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


ribbonCard half184 F18_4 table18_4 step184 18 4 3
noncomputable def z18_4 := front 18 step184
noncomputable def summary18_4 := front 18 table18_4
theorem ribbon18_4 : Ribbon.check n18_4 summary18_4 = true := by decide +kernel
theorem fdom18_4 (s t : Fin 2) : n18_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix18_4 : n18_4.mixedFirst z18_4 0 0 = true := by mixK
theorem lastMix18_4 : n18_4.mixedLast z18_4 0 0 = true := by mixK

theorem t18_4 : Certified n18_4 false frontHeaders Gradient.main step184 (n18_4.listed F18_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[8])
    exact (ranged%[8])
  · exact Ribbon.bill_ok n18_4 z18_4 summary18_4 frontHeaders rfl rfl fdom18_4 ribbon18_4 (ranged%[8])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix18_4 lastMix18_4

theorem paid184 : Earned 18 4 step184 :=
  certified_next paid183 r18_4 t18_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 5 at load 18.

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



lightCard step184 R18_5 half185 18 1 4 3
noncomputable def m18_5 := front 18 step184
noncomputable def n18_5 := back 18 half185

theorem rdom18_5 : m18_5.dominates 0 0 = true := by decide +kernel
theorem raud18_5 : m18_5.shortAudit R18_5 0 Gradient.main = true := by decide +kernel

theorem r18_5 : Certified m18_5 true rearHeaders Gradient.main half185 (m18_5.listed R18_5) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m18_5.complete_audit _ _ _ raud18_5) s
  · exact m18_5.fullRapid_ok n18_5 rearHeaders rfl (front_dom rdom18_5) (ranged%[8])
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


ribbonCard half185 F18_5 table18_5 step185 18 4 3
noncomputable def z18_5 := front 18 step185
noncomputable def summary18_5 := front 18 table18_5
theorem ribbon18_5 : Ribbon.check n18_5 summary18_5 = true := by decide +kernel
theorem fdom18_5 (s t : Fin 2) : n18_5.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix18_5 : n18_5.mixedFirst z18_5 0 0 = true := by mixK
theorem lastMix18_5 : n18_5.mixedLast z18_5 0 0 = true := by mixK

theorem t18_5 : Certified n18_5 false frontHeaders Gradient.main step185 (n18_5.listed F18_5) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[8])
    exact (ranged%[8])
  · exact Ribbon.bill_ok n18_5 z18_5 summary18_5 frontHeaders rfl rfl fdom18_5 ribbon18_5 (ranged%[8])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix18_5 lastMix18_5

theorem paid185 : Earned 18 5 step185 :=
  certified_next paid184 r18_5 t18_5

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 6 at load 18.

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



lightCard step185 R18_6 half186 18 1 4 3
noncomputable def m18_6 := front 18 step185
noncomputable def n18_6 := back 18 half186

theorem rdom18_6 : m18_6.dominates 0 0 = true := by decide +kernel
theorem raud18_6 : m18_6.shortAudit R18_6 0 Gradient.main = true := by decide +kernel

theorem r18_6 : Certified m18_6 true rearHeaders Gradient.main half186 (m18_6.listed R18_6) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m18_6.complete_audit _ _ _ raud18_6) s
  · exact m18_6.fullRapid_ok n18_6 rearHeaders rfl (front_dom rdom18_6) (ranged%[8])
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


ribbonCard half186 F18_6 table18_6 step186 18 4 3
noncomputable def z18_6 := front 18 step186
noncomputable def summary18_6 := front 18 table18_6
theorem ribbon18_6 : Ribbon.check n18_6 summary18_6 = true := by decide +kernel
theorem fdom18_6 (s t : Fin 2) : n18_6.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem firstMix18_6 : n18_6.mixedFirst z18_6 0 0 = true := by mixK
theorem lastMix18_6 : n18_6.mixedLast z18_6 0 0 = true := by mixK

theorem t18_6 : Certified n18_6 false frontHeaders Gradient.main step186 (n18_6.listed F18_6) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[8])
    exact (ranged%[8])
  · exact Ribbon.bill_ok n18_6 z18_6 summary18_6 frontHeaders rfl rfl fdom18_6 ribbon18_6 (ranged%[8])
  · decide +kernel
  · exact (ranged%[9])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix18_6 lastMix18_6

theorem paid186 : Earned 18 6 step186 :=
  certified_next paid185 r18_6 t18_6

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Check the two opening tables at load 18.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
open Invoice.Fast
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096

openingBook step186 single18 joint18 18
noncomputable def batch18 : Book := ⟨single18,joint18⟩

theorem single_ok18 (c : ℕ) (hc : c < 18) :
    checkSingle 18 step186 batch18 c = true := by
  rw [← checkSingleF_eq]; interval_cases c <;> decide +kernel

private theorem cut_on {p : ℕ → Bool} {a n c : ℕ} (h : c < a → p c = true)
    (g : Fixed.all n (fun i => p (i+a)) = true) (e : c < a+n) : p c = true := by
  by_cases k : c < a
  · exact h k
  simpa only [show c-a+a = c by omega] using Fixed.all_true g (show c-a < n by omega)
theorem jnt18_0 : Fixed.all 4 (Draft.checkBlock 18 step186 batch18) = true := by decide +kernel
theorem jnt18_1 : Fixed.all 3 (fun i => Draft.checkBlock 18 step186 batch18 (i+4)) = true := by decide +kernel
theorem jnt18_2 : Fixed.all 1 (fun i => Draft.checkBlock 18 step186 batch18 (i+7)) = true := by decide +kernel
theorem jnt18_3 : Fixed.all 3 (fun i => Draft.checkBlock 18 step186 batch18 (i+8)) = true := by decide +kernel
theorem joint_ok18 (h : ℕ) (hh : h ≤ depth 18) :
    Draft.checkBlock 18 step186 batch18 h = true := by
  rw [depth] at hh
  exact cut_on (cut_on (cut_on (Fixed.all_true jnt18_0) jnt18_1) jnt18_2) jnt18_3 (Nat.lt_succ_of_le hh)

theorem valid18 : Valid 18 step186 batch18 :=
  Draft.validBy single_ok18 joint_ok18

end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Computed
