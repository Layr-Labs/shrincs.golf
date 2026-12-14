-- Modified from Yukon 51500e80 for the memory-limited Lean build.
import ShrincsGolfCandidate.S2795.PairEJ1
set_option Elab.async false
set_option maxHeartbeats 4000000
/-! # Two owners, round 1 (`PairEJ2.lean`) -/
/-! Two owners of one group: check -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
private theorem uJ_5_0 :
    BatchJ.checkColumns 5 [0, 1, 2, 3] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_5_1 :
    BatchJ.checkColumns 5 [4, 5] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_row5 : chJ [5] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true := by
  have cols := BatchJ.columns uJ_5_0 uJ_5_1
  simp only [List.cons_append, List.nil_append] at cols
  rw [show [0, 1, 2, 3, 4, 5] = List.range (Nat.succ 5) by rfl] at cols
  exact BatchJ.full cols

private theorem uJ_6_0 :
    BatchJ.checkColumns 6 [0, 1, 2] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_6_1 :
    BatchJ.checkColumns 6 [3, 4] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_6_2 :
    BatchJ.checkColumns 6 [5, 6] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_row6 : chJ [6] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true := by
  have cols := BatchJ.columns (BatchJ.columns uJ_6_0 uJ_6_1) uJ_6_2
  simp only [List.cons_append, List.nil_append] at cols
  rw [show [0, 1, 2, 3, 4, 5, 6] = List.range (Nat.succ 6) by rfl] at cols
  exact BatchJ.full cols

private theorem uJ_7_0 :
    BatchJ.checkColumns 7 [0, 1, 2] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_7_1 :
    BatchJ.checkColumns 7 [3, 4] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_7_2 :
    BatchJ.checkColumns 7 [5] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_7_3 :
    BatchJ.checkColumns 7 [6, 7] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true :=
  by decide +kernel
private theorem uJ_row7 : chJ [7] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true := by
  have cols := BatchJ.columns (BatchJ.columns (BatchJ.columns uJ_7_0 uJ_7_1) uJ_7_2) uJ_7_3
  simp only [List.cons_append, List.nil_append] at cols
  rw [show [0, 1, 2, 3, 4, 5, 6, 7] = List.range (Nat.succ 7) by rfl] at cols
  exact BatchJ.full cols

theorem uJ_k1 : chJ [5, 6] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true := by
  have checked := BatchJ.rows uJ_row5 uJ_row6
  simpa only [List.cons_append, List.nil_append] using checked
theorem uJ_ok1 : chJ [5, 6] 8 29 28 255 B560 P64 Q40 (wY 1382 1024) PI R11 uJ = true := (by decide +kernel : WuJ = wY 1382 1024) ▸ uJ_k1
end P512G
/-! Two owners of one group: check -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
theorem uJ_k2 : chJ [7] 8 29 28 255 B560 P64 Q40 WuJ PI R11 uJ = true := uJ_row7
theorem uJ_ok2 : chJ [7] 8 29 28 255 B560 P64 Q40 (wY 1382 1024) PI R11 uJ = true := (by decide +kernel : WuJ = wY 1382 1024) ▸ uJ_k2
end P512G
