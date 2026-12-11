import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
/-! # Round 1, two leaves (`PairET1.lean`) -/
namespace P512G
set_option maxRecDepth 1000000
/- Code (6,7,7,4), leaves that part at level 1. -/
clit B11 := gTB N1 [6,7,7,4] 1
clit C11 := gTC N1 [6,7,7,4] 1
theorem B11_eq : gTB N1 [6,7,7,4] 1 = B11 := e5_eq _ _ (by decide +kernel)
theorem C11_eq : gTC N1 [6,7,7,4] 1 = C11 := e6_eq _ _ (by decide +kernel)
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuT4 := wX 4 1229 1024
clit uT4 := gnT 8 29 28 167 B480 P64 Q40 WuT4 4 1 B11 C11
theorem uT4_k : chT 8 29 28 167 B480 P64 Q40 WuT4 4 1 B11 C11 uT4 = true := by decide +kernel
theorem uT4_ok : chT 8 29 28 167 B480 P64 Q40 (wX 4 1229 1024) 4 1 B11 C11 uT4 = true := (by decide +kernel : WuT4 = wX 4 1229 1024) ▸ uT4_k
end P512G
namespace P512G
set_option maxRecDepth 1000000
/- Code (6,7,7,4), leaves that part at level 3. -/
clit B13 := gTB N1 [6,7,7,4] 3
clit C13 := gTC N1 [6,7,7,4] 3
theorem B13_eq : gTB N1 [6,7,7,4] 3 = B13 := e5_eq _ _ (by decide +kernel)
theorem C13_eq : gTC N1 [6,7,7,4] 3 = C13 := e6_eq _ _ (by decide +kernel)
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuT1 := wX 1 1229 1024
clit uT1 := gnT 8 29 28 167 B480 P64 Q40 WuT1 1 3 B13 C13
theorem uT1_k : chT 8 29 28 167 B480 P64 Q40 WuT1 1 3 B13 C13 uT1 = true := by decide +kernel
theorem uT1_ok : chT 8 29 28 167 B480 P64 Q40 (wX 1 1229 1024) 1 3 B13 C13 uT1 = true := (by decide +kernel : WuT1 = wX 1 1229 1024) ▸ uT1_k
end P512G
