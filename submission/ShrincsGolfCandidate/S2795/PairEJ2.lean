import ShrincsGolfCandidate.S2795.PairEJ1
set_option Elab.async false
/-! # Two owners, round 1 (`PairEJ2.lean`) -/
/-! Two owners of one group: check -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
theorem uJ_k1 : chJ [5, 6] 8 29 28 167 B560 P64 Q40 WuJ PI R11 uJ = true := by decide +kernel
theorem uJ_ok1 : chJ [5, 6] 8 29 28 167 B560 P64 Q40 (wY 1382 1024) PI R11 uJ = true := (by decide +kernel : WuJ = wY 1382 1024) ▸ uJ_k1
end P512G
/-! Two owners of one group: check -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
theorem uJ_k2 : chJ [7] 8 29 28 167 B560 P64 Q40 WuJ PI R11 uJ = true := by decide +kernel
theorem uJ_ok2 : chJ [7] 8 29 28 167 B560 P64 Q40 (wY 1382 1024) PI R11 uJ = true := (by decide +kernel : WuJ = wY 1382 1024) ▸ uJ_k2
end P512G
