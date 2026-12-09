import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
/-! # Two owners, round 1 (`PairEJ1.lean`) -/
/-! Two owners of one group: tables -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuJ := wY 1382 1024
clit uJ := gnJ 8 29 28 167 B560 P64 Q40 WuJ PI R11
clit uJb := gnO 8 29 28 167 1 B560 P64 Q40 WuJ R11
theorem uJb_k : chO 8 29 28 167 1 B560 P64 Q40 WuJ R11 uJb = true := by decide +kernel
theorem uJb_ok : chO 8 29 28 167 1 B560 P64 Q40 (wY 1382 1024) R11 uJb = true := (by decide +kernel : WuJ = wY 1382 1024) ▸ uJb_k
end P512G
/-! Two owners of one group: check -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
theorem uJ_k0 : chJ [0, 1, 2, 3, 4] 8 29 28 167 B560 P64 Q40 WuJ PI R11 uJ = true := by decide +kernel
theorem uJ_ok0 : chJ [0, 1, 2, 3, 4] 8 29 28 167 B560 P64 Q40 (wY 1382 1024) PI R11 uJ = true := (by decide +kernel : WuJ = wY 1382 1024) ▸ uJ_k0
end P512G
