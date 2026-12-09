import ShrincsGolfCandidate.M167_2832.SplitTab0

/-! # Heavy-path split: kernel check of the literal table, middle rounds (`SplitTabM.lean`)

The heavy files `SplitTab0`, `SplitTabM`, `SplitRun0` to `SplitRun5` import each other, so that Lake builds them one after
the other. -/

namespace ShrincsGolfCandidate.M167_2832.SplitLocal

-- One kernel check at a time: this halves the peak memory.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem ckM0 : ckA TTM 7 8 8 5 11 AMP AMN [0, 1, 2, 3] = true := by decide +kernel
theorem ckM1 : ckA TTM 7 8 8 5 11 AMP AMN [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by decide +kernel
theorem ckMK : ckK 11 AMP AMN KML = true := by decide +kernel

theorem tabM : KtabF false = KML := by
  refine tab_eq (AP := AMP) (AN := AMN) (by rfl) (by rfl) (fun i hi => ?_) ckMK
  have hc : i < 4 ∨ (4 ≤ i ∧ i < 16) := by omega
  rcases hc with hc | hc
  · exact ckA_ok ckM0 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact ckA_ok ckM1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

end ShrincsGolfCandidate.M167_2832.SplitLocal
