import ShrincsGolfCandidate.S2795.PairES2
set_option Elab.async false
/-! # Round 0, two leaves (`PairEL2.lean`)

Imports `PairES2` only so that the two never build at once (memory, `check-cost.md` section 2). -/
namespace P512G
set_option maxRecDepth 1000000
/- Code (4,6,8,8), leaves that part at level 1. -/
clit B01 := gTB N0 [4,6,8,8] 1
clit C01 := gTC N0 [4,6,8,8] 1
theorem B01_eq : gTB N0 [4,6,8,8] 1 = B01 := e5_eq _ _ (by decide +kernel)
theorem C01_eq : gTC N0 [4,6,8,8] 1 = C01 := e6_eq _ _ (by decide +kernel)
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WtFS0_4 := wL 4 1024 1233 1058
clit tFS0_4 := gnT 10 1 28 255 B560 P64 Q40 WtFS0_4 4 1 B01 C01
theorem tFS0_4_k : chT 10 1 28 255 B560 P64 Q40 WtFS0_4 4 1 B01 C01 tFS0_4 = true := by decide +kernel
theorem tFS0_4_ok : chT 10 1 28 255 B560 P64 Q40 (wL 4 1024 1233 1058) 4 1 B01 C01 tFS0_4 = true := (by decide +kernel : WtFS0_4 = wL 4 1024 1233 1058) ▸ tFS0_4_k
clit WtFS1_4 := wL 4 1024 1256 1102
clit tFS1_4 := gnT 10 1 28 255 B560 P64 Q40 WtFS1_4 4 1 B01 C01
theorem tFS1_4_k : chT 10 1 28 255 B560 P64 Q40 WtFS1_4 4 1 B01 C01 tFS1_4 = true := by decide +kernel
theorem tFS1_4_ok : chT 10 1 28 255 B560 P64 Q40 (wL 4 1024 1256 1102) 4 1 B01 C01 tFS1_4 = true := (by decide +kernel : WtFS1_4 = wL 4 1024 1256 1102) ▸ tFS1_4_k
clit WtFS2_4 := wL 4 1024 1353 1073
clit tFS2_4 := gnT 10 1 28 255 B560 P64 Q40 WtFS2_4 4 1 B01 C01
theorem tFS2_4_k : chT 10 1 28 255 B560 P64 Q40 WtFS2_4 4 1 B01 C01 tFS2_4 = true := by decide +kernel
theorem tFS2_4_ok : chT 10 1 28 255 B560 P64 Q40 (wL 4 1024 1353 1073) 4 1 B01 C01 tFS2_4 = true := (by decide +kernel : WtFS2_4 = wL 4 1024 1353 1073) ▸ tFS2_4_k
clit WtPS_4 := wL 4 1024 1476 1024
clit tPS_4 := gnT 10 1 28 255 B560 P64 Q40 WtPS_4 4 1 B01 C01
theorem tPS_4_k : chT 10 1 28 255 B560 P64 Q40 WtPS_4 4 1 B01 C01 tPS_4 = true := by decide +kernel
theorem tPS_4_ok : chT 10 1 28 255 B560 P64 Q40 (wL 4 1024 1476 1024) 4 1 B01 C01 tPS_4 = true := (by decide +kernel : WtPS_4 = wL 4 1024 1476 1024) ▸ tPS_4_k
clit WtFS3_5 := wL 5 1024 1179 1102
clit tFS3_5 := gnT 10 1 28 255 B560 P64 Q40 WtFS3_5 5 1 B01 C01
theorem tFS3_5_k : chT 10 1 28 255 B560 P64 Q40 WtFS3_5 5 1 B01 C01 tFS3_5 = true := by decide +kernel
theorem tFS3_5_ok : chT 10 1 28 255 B560 P64 Q40 (wL 5 1024 1179 1102) 5 1 B01 C01 tFS3_5 = true := (by decide +kernel : WtFS3_5 = wL 5 1024 1179 1102) ▸ tFS3_5_k
end P512G
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WtFS4_5 := wL 5 1024 1213 1073
clit tFS4_5 := gnT 10 1 28 255 B560 P64 Q40 WtFS4_5 5 1 B01 C01
theorem tFS4_5_k : chT 10 1 28 255 B560 P64 Q40 WtFS4_5 5 1 B01 C01 tFS4_5 = true := by decide +kernel
theorem tFS4_5_ok : chT 10 1 28 255 B560 P64 Q40 (wL 5 1024 1213 1073) 5 1 B01 C01 tFS4_5 = true := (by decide +kernel : WtFS4_5 = wL 5 1024 1213 1073) ▸ tFS4_5_k
clit WtPS_5 := wL 5 1024 1229 1024
clit tPS_5 := gnT 10 1 28 255 B560 P64 Q40 WtPS_5 5 1 B01 C01
theorem tPS_5_k : chT 10 1 28 255 B560 P64 Q40 WtPS_5 5 1 B01 C01 tPS_5 = true := by decide +kernel
theorem tPS_5_ok : chT 10 1 28 255 B560 P64 Q40 (wL 5 1024 1229 1024) 5 1 B01 C01 tPS_5 = true := (by decide +kernel : WtPS_5 = wL 5 1024 1229 1024) ▸ tPS_5_k
clit WtFS3_6 := wL 6 1024 1179 1102
clit tFS3_6 := gnT 10 1 28 255 B560 P64 Q40 WtFS3_6 6 1 B01 C01
theorem tFS3_6_k : chT 10 1 28 255 B560 P64 Q40 WtFS3_6 6 1 B01 C01 tFS3_6 = true := by decide +kernel
theorem tFS3_6_ok : chT 10 1 28 255 B560 P64 Q40 (wL 6 1024 1179 1102) 6 1 B01 C01 tFS3_6 = true := (by decide +kernel : WtFS3_6 = wL 6 1024 1179 1102) ▸ tFS3_6_k
clit WtFS4_6 := wL 6 1024 1213 1073
clit tFS4_6 := gnT 10 1 28 255 B560 P64 Q40 WtFS4_6 6 1 B01 C01
theorem tFS4_6_k : chT 10 1 28 255 B560 P64 Q40 WtFS4_6 6 1 B01 C01 tFS4_6 = true := by decide +kernel
theorem tFS4_6_ok : chT 10 1 28 255 B560 P64 Q40 (wL 6 1024 1213 1073) 6 1 B01 C01 tFS4_6 = true := (by decide +kernel : WtFS4_6 = wL 6 1024 1213 1073) ▸ tFS4_6_k
clit WtPS_6 := wL 6 1024 1229 1024
clit tPS_6 := gnT 10 1 28 255 B560 P64 Q40 WtPS_6 6 1 B01 C01
theorem tPS_6_k : chT 10 1 28 255 B560 P64 Q40 WtPS_6 6 1 B01 C01 tPS_6 = true := by decide +kernel
theorem tPS_6_ok : chT 10 1 28 255 B560 P64 Q40 (wL 6 1024 1229 1024) 6 1 B01 C01 tPS_6 = true := (by decide +kernel : WtPS_6 = wL 6 1024 1229 1024) ▸ tPS_6_k
end P512G
