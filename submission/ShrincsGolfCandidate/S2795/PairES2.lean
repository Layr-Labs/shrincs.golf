import ShrincsGolfCandidate.S2795.PairES1
import ShrincsGolfCandidate.S2795.PairEJ3
set_option Elab.async false
/-! # Second moments (`PairES2.lean`)

Imports `PairEJ3` only so that the two never build at once (memory, `check-cost.md` section 2). -/
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuS12 := wX 12 1229 1024
clit uS12 := gnS 8 29 28 167 B560 P64 Q40 WuS12 12 0 DL1
theorem uS12_k : chS 8 29 28 167 B560 P64 Q40 WuS12 12 0 DL1 uS12 = true := by decide +kernel
theorem uS12_ok : chS 8 29 28 167 B560 P64 Q40 (wX 12 1229 1024) 12 0 DL1 uS12 = true := (by decide +kernel : WuS12 = wX 12 1229 1024) ▸ uS12_k
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuS10 := wX 10 1229 1024
clit uS10 := gnS 8 29 28 167 B560 P64 Q40 WuS10 10 0 DL1
theorem uS10_k : chS 8 29 28 167 B560 P64 Q40 WuS10 10 0 DL1 uS10 = true := by decide +kernel
theorem uS10_ok : chS 8 29 28 167 B560 P64 Q40 (wX 10 1229 1024) 10 0 DL1 uS10 = true := (by decide +kernel : WuS10 = wX 10 1229 1024) ▸ uS10_k
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuS9 := wX 9 1229 1024
clit uS9 := gnS 8 29 28 167 B560 P64 Q40 WuS9 9 0 DL1
theorem uS9_k : chS 8 29 28 167 B560 P64 Q40 WuS9 9 0 DL1 uS9 = true := by decide +kernel
theorem uS9_ok : chS 8 29 28 167 B560 P64 Q40 (wX 9 1229 1024) 9 0 DL1 uS9 = true := (by decide +kernel : WuS9 = wX 9 1229 1024) ▸ uS9_k
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuS8 := wY 1024 1058
clit uS8 := gnS 8 29 28 167 B560 P64 Q40 WuS8 8 0 DL1
theorem uS8_k : chS 8 29 28 167 B560 P64 Q40 WuS8 8 0 DL1 uS8 = true := by decide +kernel
theorem uS8_ok : chS 8 29 28 167 B560 P64 Q40 (wY 1024 1058) 8 0 DL1 uS8 = true := (by decide +kernel : WuS8 = wY 1024 1058) ▸ uS8_k
end P512G
