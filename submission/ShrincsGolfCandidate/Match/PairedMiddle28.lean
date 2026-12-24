import ShrincsGolfCandidate.Match.PairedFlight
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Second rear card at load twenty-eight.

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


def g28_2 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step281 R28_2 half282 28 1 9 7
noncomputable def m28_2 := front 28 step281
noncomputable def n28_2 := back 28 half282

theorem rdom28_2 : m28_2.dominates 0 0 = true := by decide +kernel
theorem raud28_2 : m28_2.shortAudit R28_2 0 g28_2 = true := by decide +kernel
theorem cr_28_2_1 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 0 3 = true := by decide +kernel
theorem cr_28_2_2 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 3 5 = true := by decide +kernel
theorem cr_28_2_3 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 5 6 = true := by decide +kernel
theorem cr_28_2_4 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 6 7 = true := by decide +kernel
theorem cr_28_2_5 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 7 8 = true := by decide +kernel
theorem cr_28_2_6 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 8 9 = true := by decide +kernel
theorem cr_28_2_7 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 9 11 = true := by decide +kernel
theorem cr_28_2_8 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 11 13 = true := by decide +kernel
theorem cr_28_2_9 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 13 15 = true := by decide +kernel
theorem cr_28_2_10 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 15 17 = true := by decide +kernel
theorem cr_28_2_11 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 17 19 = true := by decide +kernel
theorem cr_28_2_12 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 19 21 = true := by decide +kernel
theorem cr_28_2_13 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 21 24 = true := by decide +kernel
theorem cr_28_2_14 : part 28 true (m28_2.fullRapid n28_2 rearHeaders) 24 29 = true := by decide +kernel
theorem ar0_28_2_1 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 0 4 = true := by decide +kernel
theorem ar0_28_2_2 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 4 6 = true := by decide +kernel
theorem ar0_28_2_3 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 6 7 = true := by decide +kernel
theorem ar0_28_2_4 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 7 8 = true := by decide +kernel
theorem ar0_28_2_5 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 8 9 = true := by decide +kernel
theorem ar0_28_2_6 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 9 12 = true := by decide +kernel
theorem ar0_28_2_7 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 12 15 = true := by decide +kernel
theorem ar0_28_2_8 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 15 18 = true := by decide +kernel
theorem ar0_28_2_9 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 18 21 = true := by decide +kernel
theorem ar0_28_2_10 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 21 24 = true := by decide +kernel
theorem ar0_28_2_11 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 0 k z c) (n28_2.shown 0 k z c)) 24 29 = true := by decide +kernel
theorem ar1_28_2_1 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 0 4 = true := by decide +kernel
theorem ar1_28_2_2 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 4 6 = true := by decide +kernel
theorem ar1_28_2_3 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 6 7 = true := by decide +kernel
theorem ar1_28_2_4 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 7 8 = true := by decide +kernel
theorem ar1_28_2_5 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 8 9 = true := by decide +kernel
theorem ar1_28_2_6 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 9 12 = true := by decide +kernel
theorem ar1_28_2_7 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 12 15 = true := by decide +kernel
theorem ar1_28_2_8 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 15 18 = true := by decide +kernel
theorem ar1_28_2_9 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 18 21 = true := by decide +kernel
theorem ar1_28_2_10 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 21 24 = true := by decide +kernel
theorem ar1_28_2_11 : part 28 true (fun k z c => Nat.ble (m28_2.narrowRemote R28_2 g28_2 28 true 1 k z c) (n28_2.shown 1 k z c)) 24 29 = true := by decide +kernel

theorem r28_2 : Certified m28_2 true rearHeaders g28_2 half282 (m28_2.listed R28_2) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m28_2.complete_audit _ _ _ raud28_2) s
  · exact m28_2.fullRapid_ok n28_2 rearHeaders rfl (front_dom rdom28_2) (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cr_28_2_1 cr_28_2_2) cr_28_2_3) cr_28_2_4) cr_28_2_5) cr_28_2_6) cr_28_2_7) cr_28_2_8) cr_28_2_9) cr_28_2_10) cr_28_2_11) cr_28_2_12) cr_28_2_13) cr_28_2_14))
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join ar0_28_2_1 ar0_28_2_2) ar0_28_2_3) ar0_28_2_4) ar0_28_2_5) ar0_28_2_6) ar0_28_2_7) ar0_28_2_8) ar0_28_2_9) ar0_28_2_10) ar0_28_2_11))
    exact (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join ar1_28_2_1 ar1_28_2_2) ar1_28_2_3) ar1_28_2_4) ar1_28_2_5) ar1_28_2_6) ar1_28_2_7) ar1_28_2_8) ar1_28_2_9) ar1_28_2_10) ar1_28_2_11))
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

-- 2026-12-19, Kasimir. Second front card at load twenty-eight.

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


ribbonCard half282 F28_2 table28_2 step282 28 9 7
noncomputable def z28_2 := front 28 step282
noncomputable def summary28_2 := front 28 table28_2
theorem ribbon28_2 : Ribbon.check n28_2 summary28_2 = true := by decide +kernel
theorem fdom28_2 (s t : Fin 2) : n28_2.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem sr0_28_2_1 : part 28 true (n28_2.shortRow F28_2 0 g28_2) 0 4 = true := by decide +kernel
theorem sr0_28_2_2 : part 28 true (n28_2.shortRow F28_2 0 g28_2) 4 6 = true := by decide +kernel
theorem sr0_28_2_3 : part 28 true (n28_2.shortRow F28_2 0 g28_2) 6 7 = true := by decide +kernel
theorem sr0_28_2_4 : part 28 true (n28_2.shortRow F28_2 0 g28_2) 7 8 = true := by decide +kernel
theorem sr0_28_2_5 : part 28 true (n28_2.shortRow F28_2 0 g28_2) 8 9 = true := by decide +kernel
theorem sr0_28_2_6 : part 28 true (n28_2.shortRow F28_2 0 g28_2) 9 29 = true := by decide +kernel
theorem sr1_28_2_1 : part 28 true (n28_2.shortRow F28_2 1 g28_2) 0 4 = true := by decide +kernel
theorem sr1_28_2_2 : part 28 true (n28_2.shortRow F28_2 1 g28_2) 4 6 = true := by decide +kernel
theorem sr1_28_2_3 : part 28 true (n28_2.shortRow F28_2 1 g28_2) 6 7 = true := by decide +kernel
theorem sr1_28_2_4 : part 28 true (n28_2.shortRow F28_2 1 g28_2) 7 8 = true := by decide +kernel
theorem sr1_28_2_5 : part 28 true (n28_2.shortRow F28_2 1 g28_2) 8 9 = true := by decide +kernel
theorem sr1_28_2_6 : part 28 true (n28_2.shortRow F28_2 1 g28_2) 9 29 = true := by decide +kernel
theorem cf_28_2_1 : part 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_28_2_2 : part 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_28_2_3 : part 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_28_2_4 : part 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_28_2_5a : strip 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 7 0 13 = true := by decide +kernel
theorem cf_28_2_5b : strip 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 7 13 22 = true := by decide +kernel
theorem cf_28_2_5 : part 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 7 8 = true := strip_join (by decide) cf_28_2_5a cf_28_2_5b
theorem cf_28_2_6a : strip 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 8 0 13 = true := by decide +kernel
theorem cf_28_2_6b : strip 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 8 13 21 = true := by decide +kernel
theorem cf_28_2_6 : part 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 8 9 = true := strip_join (by decide) cf_28_2_6a cf_28_2_6b
theorem cf_28_2_7 : part 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_28_2_8 : part 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_28_2_9 : part 28 false (Ribbon.bill n28_2 z28_2 summary28_2 frontHeaders) 22 29 = true := by decide +kernel
theorem af_28_2_1 : part 28 false (fun k z c => Nat.ble (n28_2.narrowRemote F28_2 g28_2 28 false 0 k z c) (z28_2.shown 0 k z c)) 0 5 = true := by decide +kernel
theorem af_28_2_2 : part 28 false (fun k z c => Nat.ble (n28_2.narrowRemote F28_2 g28_2 28 false 0 k z c) (z28_2.shown 0 k z c)) 5 7 = true := by decide +kernel
theorem af_28_2_3 : part 28 false (fun k z c => Nat.ble (n28_2.narrowRemote F28_2 g28_2 28 false 0 k z c) (z28_2.shown 0 k z c)) 7 9 = true := by decide +kernel
theorem af_28_2_4 : part 28 false (fun k z c => Nat.ble (n28_2.narrowRemote F28_2 g28_2 28 false 0 k z c) (z28_2.shown 0 k z c)) 9 12 = true := by decide +kernel
theorem af_28_2_5 : part 28 false (fun k z c => Nat.ble (n28_2.narrowRemote F28_2 g28_2 28 false 0 k z c) (z28_2.shown 0 k z c)) 12 15 = true := by decide +kernel
theorem af_28_2_6 : part 28 false (fun k z c => Nat.ble (n28_2.narrowRemote F28_2 g28_2 28 false 0 k z c) (z28_2.shown 0 k z c)) 15 18 = true := by decide +kernel
theorem af_28_2_7 : part 28 false (fun k z c => Nat.ble (n28_2.narrowRemote F28_2 g28_2 28 false 0 k z c) (z28_2.shown 0 k z c)) 18 21 = true := by decide +kernel
theorem af_28_2_8 : part 28 false (fun k z c => Nat.ble (n28_2.narrowRemote F28_2 g28_2 28 false 0 k z c) (z28_2.shown 0 k z c)) 21 24 = true := by decide +kernel
theorem af_28_2_9 : part 28 false (fun k z c => Nat.ble (n28_2.narrowRemote F28_2 g28_2 28 false 0 k z c) (z28_2.shown 0 k z c)) 24 29 = true := by decide +kernel
theorem firstMix28_2 : n28_2.mixedFirst z28_2 0 0 = true := by decide +kernel
theorem lastMix28_2 : n28_2.mixedLast z28_2 0 0 = true := by decide +kernel

theorem t28_2 : Certified n28_2 false frontHeaders g28_2 step282 (n28_2.listed F28_2) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (scanned_parts (part_join (part_join (part_join (part_join (part_join sr0_28_2_1 sr0_28_2_2) sr0_28_2_3) sr0_28_2_4) sr0_28_2_5) sr0_28_2_6))
    exact (scanned_parts (part_join (part_join (part_join (part_join (part_join sr1_28_2_1 sr1_28_2_2) sr1_28_2_3) sr1_28_2_4) sr1_28_2_5) sr1_28_2_6))
  · exact Ribbon.bill_ok n28_2 z28_2 summary28_2 frontHeaders rfl rfl fdom28_2 ribbon28_2 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_28_2_1 cf_28_2_2) cf_28_2_3) cf_28_2_4) cf_28_2_5) cf_28_2_6) cf_28_2_7) cf_28_2_8) cf_28_2_9))
  · decide +kernel
  · exact (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join af_28_2_1 af_28_2_2) af_28_2_3) af_28_2_4) af_28_2_5) af_28_2_6) af_28_2_7) af_28_2_8) af_28_2_9))
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix28_2 lastMix28_2

theorem paid282 : Earned 28 2 step282 :=
  certified_next (first_at 28 (by decide)) r28_2 t28_2

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 3 at load 28.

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


def g28_3 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step282 R28_3 half283 28 1 9 7
noncomputable def m28_3 := front 28 step282
noncomputable def n28_3 := back 28 half283

theorem rdom28_3 : m28_3.dominates 0 0 = true := by decide +kernel
theorem raud28_3 : m28_3.shortAudit R28_3 0 g28_3 = true := by decide +kernel

theorem r28_3 : Certified m28_3 true rearHeaders g28_3 half283 (m28_3.listed R28_3) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m28_3.complete_audit _ _ _ raud28_3) s
  · exact m28_3.fullRapid_ok n28_3 rearHeaders rfl (front_dom rdom28_3) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[4,6,7,8,9,12,15,18,21,24])
    exact (ranged%[4,6,7,8,9,12,15,18,21,24])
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


ribbonCard half283 F28_3 table28_3 step283 28 9 7
noncomputable def z28_3 := front 28 step283
noncomputable def summary28_3 := front 28 table28_3
theorem ribbon28_3 : Ribbon.check n28_3 summary28_3 = true := by decide +kernel
theorem fdom28_3 (s t : Fin 2) : n28_3.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_28_3_1 : part 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_28_3_2 : part 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_28_3_3 : part 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_28_3_4 : part 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_28_3_5a : strip 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 7 0 13 = true := by decide +kernel
theorem cf_28_3_5b : strip 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 7 13 22 = true := by decide +kernel
theorem cf_28_3_5 : part 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 7 8 = true := strip_join (by decide) cf_28_3_5a cf_28_3_5b
theorem cf_28_3_6a : strip 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 8 0 13 = true := by decide +kernel
theorem cf_28_3_6b : strip 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 8 13 21 = true := by decide +kernel
theorem cf_28_3_6 : part 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 8 9 = true := strip_join (by decide) cf_28_3_6a cf_28_3_6b
theorem cf_28_3_7 : part 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_28_3_8 : part 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_28_3_9 : part 28 false (Ribbon.bill n28_3 z28_3 summary28_3 frontHeaders) 22 29 = true := by decide +kernel
theorem firstMix28_3 : n28_3.mixedFirst z28_3 0 0 = true := by decide +kernel
theorem lastMix28_3 : n28_3.mixedLast z28_3 0 0 = true := by decide +kernel

theorem t28_3 : Certified n28_3 false frontHeaders g28_3 step283 (n28_3.listed F28_3) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n28_3 z28_3 summary28_3 frontHeaders rfl rfl fdom28_3 ribbon28_3 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_28_3_1 cf_28_3_2) cf_28_3_3) cf_28_3_4) cf_28_3_5) cf_28_3_6) cf_28_3_7) cf_28_3_8) cf_28_3_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix28_3 lastMix28_3

theorem paid283 : Earned 28 3 step283 :=
  certified_next paid282 r28_3 t28_3

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Paired update 4 at load 28.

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


def g28_4 : Gradient := ⟨9,7,by decide,by decide⟩

lightCard step283 R28_4 half284 28 1 9 7
noncomputable def m28_4 := front 28 step283
noncomputable def n28_4 := back 28 half284

theorem rdom28_4 : m28_4.dominates 0 0 = true := by decide +kernel
theorem raud28_4 : m28_4.shortAudit R28_4 0 g28_4 = true := by decide +kernel

theorem r28_4 : Certified m28_4 true rearHeaders g28_4 half284 (m28_4.listed R28_4) := by
  refine certifyRear ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply audited _ _ _ _ rfl
    exact auditFront (m28_4.complete_audit _ _ _ raud28_4) s
  · exact m28_4.fullRapid_ok n28_4 rearHeaders rfl (front_dom rdom28_4) (ranged%[3,5,6,7,8,9,11,13,15,17,19,21,24])
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i
    fin_cases i
    · exact (ranged%[4,6,7,8,9,12,15,18,21,24])
    exact (ranged%[4,6,7,8,9,12,15,18,21,24])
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


ribbonCard half284 F28_4 table28_4 step284 28 9 7
noncomputable def z28_4 := front 28 step284
noncomputable def summary28_4 := front 28 table28_4
theorem ribbon28_4 : Ribbon.check n28_4 summary28_4 = true := by decide +kernel
theorem fdom28_4 (s t : Fin 2) : n28_4.dominates s t = true := by
  fin_cases s <;> fin_cases t <;> decide +kernel
theorem cf_28_4_1 : part 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 0 3 = true := by decide +kernel
theorem cf_28_4_2 : part 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 3 5 = true := by decide +kernel
theorem cf_28_4_3 : part 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 5 6 = true := by decide +kernel
theorem cf_28_4_4 : part 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 6 7 = true := by decide +kernel
theorem cf_28_4_5a : strip 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 7 0 13 = true := by decide +kernel
theorem cf_28_4_5b : strip 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 7 13 22 = true := by decide +kernel
theorem cf_28_4_5 : part 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 7 8 = true := strip_join (by decide) cf_28_4_5a cf_28_4_5b
theorem cf_28_4_6a : strip 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 8 0 13 = true := by decide +kernel
theorem cf_28_4_6b : strip 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 8 13 21 = true := by decide +kernel
theorem cf_28_4_6 : part 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 8 9 = true := strip_join (by decide) cf_28_4_6a cf_28_4_6b
theorem cf_28_4_7 : part 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 9 16 = true := by decide +kernel
theorem cf_28_4_8 : part 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 16 22 = true := by decide +kernel
theorem cf_28_4_9 : part 28 false (Ribbon.bill n28_4 z28_4 summary28_4 frontHeaders) 22 29 = true := by decide +kernel
theorem firstMix28_4 : n28_4.mixedFirst z28_4 0 0 = true := by decide +kernel
theorem lastMix28_4 : n28_4.mixedLast z28_4 0 0 = true := by decide +kernel

theorem t28_4 : Certified n28_4 false frontHeaders g28_4 step284 (n28_4.listed F28_4) := by
  refine certifyFront ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro s
    apply short_reserve _ _ _ _ rfl
    fin_cases s
    · exact (ranged%[4,6,7,8,9])
    exact (ranged%[4,6,7,8,9])
  · exact Ribbon.bill_ok n28_4 z28_4 summary28_4 frontHeaders rfl rfl fdom28_4 ribbon28_4 (scanned_parts (part_join (part_join (part_join (part_join (part_join (part_join (part_join (part_join cf_28_4_1 cf_28_4_2) cf_28_4_3) cf_28_4_4) cf_28_4_5) cf_28_4_6) cf_28_4_7) cf_28_4_8) cf_28_4_9))
  · decide +kernel
  · exact (ranged%[5,7,9,12,15,18,21,24])
  · decide +kernel
  · decide +kernel
  exact mixed_halves _ _ _ _ firstMix28_4 lastMix28_4

theorem paid284 : Earned 28 4 step284 :=
  certified_next paid283 r28_4 t28_4

end Invoice.Fast

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
