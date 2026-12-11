import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
/-! # Round 0, two leaves (`PairEL4.lean`) -/
namespace P512G
set_option maxRecDepth 1000000
/- Code (4,6,8,8), leaves that part at level 3. -/
clit B03 := gTB N0 [4,6,8,8] 3
clit C03 := gTC N0 [4,6,8,8] 3
theorem B03_eq : gTB N0 [4,6,8,8] 3 = B03 := e5_eq _ _ (by decide +kernel)
theorem C03_eq : gTC N0 [4,6,8,8] 3 = C03 := e6_eq _ _ (by decide +kernel)
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WtFS3_1 := wL 1 1024 1179 1102
clit tFS3_1 := gnT 10 1 28 173 B560 P64 Q40 WtFS3_1 1 3 B03 C03
theorem tFS3_1_k : chT 10 1 28 173 B560 P64 Q40 WtFS3_1 1 3 B03 C03 tFS3_1 = true := by decide +kernel
theorem tFS3_1_ok : chT 10 1 28 173 B560 P64 Q40 (wL 1 1024 1179 1102) 1 3 B03 C03 tFS3_1 = true := (by decide +kernel : WtFS3_1 = wL 1 1024 1179 1102) ▸ tFS3_1_k
clit WtFS4_1 := wL 1 1024 1213 1073
clit tFS4_1 := gnT 10 1 28 173 B560 P64 Q40 WtFS4_1 1 3 B03 C03
theorem tFS4_1_k : chT 10 1 28 173 B560 P64 Q40 WtFS4_1 1 3 B03 C03 tFS4_1 = true := by decide +kernel
theorem tFS4_1_ok : chT 10 1 28 173 B560 P64 Q40 (wL 1 1024 1213 1073) 1 3 B03 C03 tFS4_1 = true := (by decide +kernel : WtFS4_1 = wL 1 1024 1213 1073) ▸ tFS4_1_k
clit WtPS_1 := wL 1 1024 1229 1024
clit tPS_1 := gnT 10 1 28 173 B560 P64 Q40 WtPS_1 1 3 B03 C03
theorem tPS_1_k : chT 10 1 28 173 B560 P64 Q40 WtPS_1 1 3 B03 C03 tPS_1 = true := by decide +kernel
theorem tPS_1_ok : chT 10 1 28 173 B560 P64 Q40 (wL 1 1024 1229 1024) 1 3 B03 C03 tPS_1 = true := (by decide +kernel : WtPS_1 = wL 1 1024 1229 1024) ▸ tPS_1_k
end P512G
