import ShrincsGolfCandidate.M167_2832.SplitTab

/-! # Heavy-path split: kernel check of the literal table, round 0 (`SplitTab0.lean`)

The heavy files `SplitTab0`, `SplitTabM`, `SplitRun0` to `SplitRun5` import each other, so that Lake builds them one after
the other. -/

namespace ShrincsGolfCandidate.M167_2832.SplitLocal

-- One kernel check at a time: this halves the peak memory.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem ck00 : ckA TT0 7 9 10 10 9 A0P A0N [0] = true := by decide +kernel
theorem ck01 : ckA TT0 7 9 10 10 9 A0P A0N [1, 2, 3] = true := by decide +kernel
theorem ck02 : ckA TT0 7 9 10 10 9 A0P A0N [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by decide +kernel
theorem ck0K : ckK 9 A0P A0N K0L = true := by decide +kernel

theorem tab0 : KtabF true = K0L := by
  refine tab_eq (AP := A0P) (AN := A0N) (by rfl) (by rfl) (fun i hi => ?_) ck0K
  have hc : i < 1 ∨ (1 ≤ i ∧ i < 4) ∨ (4 ≤ i ∧ i < 16) := by omega
  rcases hc with hc | hc | hc
  · exact ckA_ok ck00 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact ckA_ok ck01 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · exact ckA_ok ck02 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

end ShrincsGolfCandidate.M167_2832.SplitLocal
