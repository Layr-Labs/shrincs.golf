import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
/-! # Round 0, two leaves (`PairEL3.lean`) -/
namespace P512G
set_option maxRecDepth 1000000
/- Code (4,6,8,8), leaves that part at level 2. -/
clit B02 := gTB N0 [4,6,8,8] 2
clit C02 := gTC N0 [4,6,8,8] 2
theorem B02_eq : gTB N0 [4,6,8,8] 2 = B02 := e5_eq _ _ (by decide +kernel)
theorem C02_eq : gTC N0 [4,6,8,8] 2 = C02 := e6_eq _ _ (by decide +kernel)
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WtFS3_2 := wL 2 1024 1179 1102
clit tFS3_2 := gnT 10 1 28 255 B560 P64 Q40 WtFS3_2 2 2 B02 C02
theorem tFS3_2_k : chT 10 1 28 255 B560 P64 Q40 WtFS3_2 2 2 B02 C02 tFS3_2 = true := by decide +kernel
theorem tFS3_2_ok : chT 10 1 28 255 B560 P64 Q40 (wL 2 1024 1179 1102) 2 2 B02 C02 tFS3_2 = true := (by decide +kernel : WtFS3_2 = wL 2 1024 1179 1102) ▸ tFS3_2_k
clit WtFS4_2 := wL 2 1024 1213 1073
clit tFS4_2 := gnT 10 1 28 255 B560 P64 Q40 WtFS4_2 2 2 B02 C02
theorem tFS4_2_k : chT 10 1 28 255 B560 P64 Q40 WtFS4_2 2 2 B02 C02 tFS4_2 = true := by decide +kernel
theorem tFS4_2_ok : chT 10 1 28 255 B560 P64 Q40 (wL 2 1024 1213 1073) 2 2 B02 C02 tFS4_2 = true := (by decide +kernel : WtFS4_2 = wL 2 1024 1213 1073) ▸ tFS4_2_k
clit WtPS_2 := wL 2 1024 1229 1024
clit tPS_2 := gnT 10 1 28 255 B560 P64 Q40 WtPS_2 2 2 B02 C02
theorem tPS_2_k : chT 10 1 28 255 B560 P64 Q40 WtPS_2 2 2 B02 C02 tPS_2 = true := by decide +kernel
theorem tPS_2_ok : chT 10 1 28 255 B560 P64 Q40 (wL 2 1024 1229 1024) 2 2 B02 C02 tPS_2 = true := (by decide +kernel : WtPS_2 = wL 2 1024 1229 1024) ▸ tPS_2_k
end P512G
