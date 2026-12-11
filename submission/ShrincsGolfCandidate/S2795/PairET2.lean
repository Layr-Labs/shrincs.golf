import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
/-! # Round 1, two leaves (`PairET2.lean`) -/
namespace P512G
set_option maxRecDepth 1000000
/- Code (6,7,7,4), leaves that part at level 0. -/
clit B10 := gTB N1 [6,7,7,4] 0
clit C10 := gTC N1 [6,7,7,4] 0
theorem B10_eq : gTB N1 [6,7,7,4] 0 = B10 := e5_eq _ _ (by decide +kernel)
theorem C10_eq : gTC N1 [6,7,7,4] 0 = C10 := e6_eq _ _ (by decide +kernel)
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuT8 := wY 1024 1058
clit uT8 := gnT 8 29 28 255 B480 P64 Q40 WuT8 8 0 B10 C10
theorem uT8_k : chT 8 29 28 255 B480 P64 Q40 WuT8 8 0 B10 C10 uT8 = true := by decide +kernel
theorem uT8_ok : chT 8 29 28 255 B480 P64 Q40 (wY 1024 1058) 8 0 B10 C10 uT8 = true := (by decide +kernel : WuT8 = wY 1024 1058) ▸ uT8_k
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuT12 := wX 12 1229 1024
clit uT12 := gnT 8 29 28 255 B480 P64 Q40 WuT12 12 0 B10 C10
theorem uT12_k : chT 8 29 28 255 B480 P64 Q40 WuT12 12 0 B10 C10 uT12 = true := by decide +kernel
theorem uT12_ok : chT 8 29 28 255 B480 P64 Q40 (wX 12 1229 1024) 12 0 B10 C10 uT12 = true := (by decide +kernel : WuT12 = wX 12 1229 1024) ▸ uT12_k
end P512G
