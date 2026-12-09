import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
/-! # Second moments (`PairES1.lean`) -/
/-! Literal of the weight-free own part of the second moments, code (6,7,7,4) -/
namespace P512G
set_option maxRecDepth 1000000
clit PR := PRg
theorem PR_eq : PRg = PR := e3_eq _ _ (by decide +kernel)
clit DL1 := DLg 8 PR R11
theorem DL1_k : DLg 8 PR R11 = DL1 := eqL_eq e3_eq _ _ (by decide +kernel)
theorem DL1_eq : DLg 8 PRg (grT N1 [6, 7, 7, 4] 1) = DL1 := by rw [PR_eq, R11_eq, DL1_k]
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuS4 := wX 4 1229 1024
clit uS4 := gnS 8 29 28 167 B560 P64 Q40 WuS4 4 1 DL1
theorem uS4_k : chS 8 29 28 167 B560 P64 Q40 WuS4 4 1 DL1 uS4 = true := by decide +kernel
theorem uS4_ok : chS 8 29 28 167 B560 P64 Q40 (wX 4 1229 1024) 4 1 DL1 uS4 = true := (by decide +kernel : WuS4 = wX 4 1229 1024) ▸ uS4_k
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuS2 := wX 2 1229 1024
clit uS2 := gnS 8 29 28 167 B560 P64 Q40 WuS2 2 2 DL1
theorem uS2_k : chS 8 29 28 167 B560 P64 Q40 WuS2 2 2 DL1 uS2 = true := by decide +kernel
theorem uS2_ok : chS 8 29 28 167 B560 P64 Q40 (wX 2 1229 1024) 2 2 DL1 uS2 = true := (by decide +kernel : WuS2 = wX 2 1229 1024) ▸ uS2_k
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuS1 := wX 1 1229 1024
clit uS1 := gnS 8 29 28 167 B560 P64 Q40 WuS1 1 3 DL1
theorem uS1_k : chS 8 29 28 167 B560 P64 Q40 WuS1 1 3 DL1 uS1 = true := by decide +kernel
theorem uS1_ok : chS 8 29 28 167 B560 P64 Q40 (wX 1 1229 1024) 1 3 DL1 uS1 = true := (by decide +kernel : WuS1 = wX 1 1229 1024) ▸ uS1_k
end P512G
