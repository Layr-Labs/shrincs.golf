import ShrincsGolfCandidate.S2795.PairEF
set_option Elab.async false
/-! # Round 0, two leaves (`PairEL1.lean`) -/
namespace P512G
set_option maxRecDepth 1000000
/- Code (4,6,8,8), leaves that part at level 0. -/
clit B00 := gTB N0 [4,6,8,8] 0
clit C00 := gTC N0 [4,6,8,8] 0
theorem B00_eq : gTB N0 [4,6,8,8] 0 = B00 := e5_eq _ _ (by decide +kernel)
theorem C00_eq : gTC N0 [4,6,8,8] 0 = C00 := e6_eq _ _ (by decide +kernel)
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WtFS0_8 := wL 8 1024 1233 1058
clit tFS0_8 := gnT 10 1 28 255 B560 P64 Q40 WtFS0_8 8 0 B00 C00
theorem tFS0_8_k : chT 10 1 28 255 B560 P64 Q40 WtFS0_8 8 0 B00 C00 tFS0_8 = true := by decide +kernel
theorem tFS0_8_ok : chT 10 1 28 255 B560 P64 Q40 (wL 8 1024 1233 1058) 8 0 B00 C00 tFS0_8 = true := (by decide +kernel : WtFS0_8 = wL 8 1024 1233 1058) ▸ tFS0_8_k
clit WtFS1_8 := wL 8 1024 1256 1102
clit tFS1_8 := gnT 10 1 28 255 B560 P64 Q40 WtFS1_8 8 0 B00 C00
theorem tFS1_8_k : chT 10 1 28 255 B560 P64 Q40 WtFS1_8 8 0 B00 C00 tFS1_8 = true := by decide +kernel
theorem tFS1_8_ok : chT 10 1 28 255 B560 P64 Q40 (wL 8 1024 1256 1102) 8 0 B00 C00 tFS1_8 = true := (by decide +kernel : WtFS1_8 = wL 8 1024 1256 1102) ▸ tFS1_8_k
clit WtFS2_8 := wL 8 1024 1353 1073
clit tFS2_8 := gnT 10 1 28 255 B560 P64 Q40 WtFS2_8 8 0 B00 C00
theorem tFS2_8_k : chT 10 1 28 255 B560 P64 Q40 WtFS2_8 8 0 B00 C00 tFS2_8 = true := by decide +kernel
theorem tFS2_8_ok : chT 10 1 28 255 B560 P64 Q40 (wL 8 1024 1353 1073) 8 0 B00 C00 tFS2_8 = true := (by decide +kernel : WtFS2_8 = wL 8 1024 1353 1073) ▸ tFS2_8_k
clit WtPS_8 := wL 8 1024 1476 1024
clit tPS_8 := gnT 10 1 28 255 B560 P64 Q40 WtPS_8 8 0 B00 C00
theorem tPS_8_k : chT 10 1 28 255 B560 P64 Q40 WtPS_8 8 0 B00 C00 tPS_8 = true := by decide +kernel
theorem tPS_8_ok : chT 10 1 28 255 B560 P64 Q40 (wL 8 1024 1476 1024) 8 0 B00 C00 tPS_8 = true := (by decide +kernel : WtPS_8 = wL 8 1024 1476 1024) ▸ tPS_8_k
clit WtFS3_9 := wL 9 1024 1179 1102
clit tFS3_9 := gnT 10 1 28 255 B560 P64 Q40 WtFS3_9 9 0 B00 C00
theorem tFS3_9_k : chT 10 1 28 255 B560 P64 Q40 WtFS3_9 9 0 B00 C00 tFS3_9 = true := by decide +kernel
theorem tFS3_9_ok : chT 10 1 28 255 B560 P64 Q40 (wL 9 1024 1179 1102) 9 0 B00 C00 tFS3_9 = true := (by decide +kernel : WtFS3_9 = wL 9 1024 1179 1102) ▸ tFS3_9_k
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WtFS4_9 := wL 9 1024 1213 1073
clit tFS4_9 := gnT 10 1 28 255 B560 P64 Q40 WtFS4_9 9 0 B00 C00
theorem tFS4_9_k : chT 10 1 28 255 B560 P64 Q40 WtFS4_9 9 0 B00 C00 tFS4_9 = true := by decide +kernel
theorem tFS4_9_ok : chT 10 1 28 255 B560 P64 Q40 (wL 9 1024 1213 1073) 9 0 B00 C00 tFS4_9 = true := (by decide +kernel : WtFS4_9 = wL 9 1024 1213 1073) ▸ tFS4_9_k
clit WtPS_9 := wL 9 1024 1229 1024
clit tPS_9 := gnT 10 1 28 255 B560 P64 Q40 WtPS_9 9 0 B00 C00
theorem tPS_9_k : chT 10 1 28 255 B560 P64 Q40 WtPS_9 9 0 B00 C00 tPS_9 = true := by decide +kernel
theorem tPS_9_ok : chT 10 1 28 255 B560 P64 Q40 (wL 9 1024 1229 1024) 9 0 B00 C00 tPS_9 = true := (by decide +kernel : WtPS_9 = wL 9 1024 1229 1024) ▸ tPS_9_k
clit WtFS3_10 := wL 10 1024 1179 1102
clit tFS3_10 := gnT 10 1 28 255 B560 P64 Q40 WtFS3_10 10 0 B00 C00
theorem tFS3_10_k : chT 10 1 28 255 B560 P64 Q40 WtFS3_10 10 0 B00 C00 tFS3_10 = true := by decide +kernel
theorem tFS3_10_ok : chT 10 1 28 255 B560 P64 Q40 (wL 10 1024 1179 1102) 10 0 B00 C00 tFS3_10 = true := (by decide +kernel : WtFS3_10 = wL 10 1024 1179 1102) ▸ tFS3_10_k
clit WtFS4_10 := wL 10 1024 1213 1073
clit tFS4_10 := gnT 10 1 28 255 B560 P64 Q40 WtFS4_10 10 0 B00 C00
theorem tFS4_10_k : chT 10 1 28 255 B560 P64 Q40 WtFS4_10 10 0 B00 C00 tFS4_10 = true := by decide +kernel
theorem tFS4_10_ok : chT 10 1 28 255 B560 P64 Q40 (wL 10 1024 1213 1073) 10 0 B00 C00 tFS4_10 = true := (by decide +kernel : WtFS4_10 = wL 10 1024 1213 1073) ▸ tFS4_10_k
clit WtPS_10 := wL 10 1024 1229 1024
clit tPS_10 := gnT 10 1 28 255 B560 P64 Q40 WtPS_10 10 0 B00 C00
theorem tPS_10_k : chT 10 1 28 255 B560 P64 Q40 WtPS_10 10 0 B00 C00 tPS_10 = true := by decide +kernel
theorem tPS_10_ok : chT 10 1 28 255 B560 P64 Q40 (wL 10 1024 1229 1024) 10 0 B00 C00 tPS_10 = true := (by decide +kernel : WtPS_10 = wL 10 1024 1229 1024) ▸ tPS_10_k
end P512G
