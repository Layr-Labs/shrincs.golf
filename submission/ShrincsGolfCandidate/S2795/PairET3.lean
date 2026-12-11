import ShrincsGolfCandidate.S2795.PairET2
set_option Elab.async false
/-! # Round 1, two leaves (`PairET3.lean`) -/
namespace P512G
set_option maxRecDepth 1000000
/- Code (6,7,7,4), leaves that part at level 2. -/
clit B12 := gTB N1 [6,7,7,4] 2
clit C12 := gTC N1 [6,7,7,4] 2
theorem B12_eq : gTB N1 [6,7,7,4] 2 = B12 := e5_eq _ _ (by decide +kernel)
theorem C12_eq : gTC N1 [6,7,7,4] 2 = C12 := e6_eq _ _ (by decide +kernel)
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuT2 := wX 2 1229 1024
clit uT2 := gnT 8 29 28 255 B480 P64 Q40 WuT2 2 2 B12 C12
theorem uT2_k : chT 8 29 28 255 B480 P64 Q40 WuT2 2 2 B12 C12 uT2 = true := by decide +kernel
theorem uT2_ok : chT 8 29 28 255 B480 P64 Q40 (wX 2 1229 1024) 2 2 B12 C12 uT2 = true := (by decide +kernel : WuT2 = wX 2 1229 1024) ▸ uT2_k
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuT10 := wX 10 1229 1024
clit uT10 := gnT 8 29 28 255 B480 P64 Q40 WuT10 10 0 B10 C10
theorem uT10_k : chT 8 29 28 255 B480 P64 Q40 WuT10 10 0 B10 C10 uT10 = true := by decide +kernel
theorem uT10_ok : chT 8 29 28 255 B480 P64 Q40 (wX 10 1229 1024) 10 0 B10 C10 uT10 = true := (by decide +kernel : WuT10 = wX 10 1229 1024) ▸ uT10_k
end P512G
