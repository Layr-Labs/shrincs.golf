import ShrincsGolfCandidate.S2795.MeanQ128r12
set_option debug.skipKernelTC true

/-! Mean direct coverage after 128 signatures: kernel checks of rounds 0. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
namespace Q128
theorem z_14 : allR 92 37 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_13 : allR 78 14 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_12 : allR 68 10 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_11 : allR 60 8 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_10 : allR 47 13 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_9 : allR 38 9 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_8 : allR 32 6 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_7 : allR 26 6 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_6 : allR 21 5 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_5 : allR 17 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_4 : allR 13 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_3 : allR 9 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_2 : allR 6 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_1 : allR 3 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z_0 : allR 0 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z : all 129 (fZ 128 724 Gs Rs Cs) = true := (join _ 92 37 129 rfl z_14 (join _ 78 14 92 rfl z_13 (join _ 68 10 78 rfl z_12 (join _ 60 8 68 rfl z_11 (join _ 47 13 60 rfl z_10 (join _ 38 9 47 rfl z_9 (join _ 32 6 38 rfl z_8 (join _ 26 6 32 rfl z_7 (join _ 21 5 26 rfl z_6 (join _ 17 4 21 rfl z_5 (join _ 13 4 17 rfl z_4 (join _ 9 4 13 rfl z_3 (join _ 6 3 9 rfl z_2 (join _ 3 3 6 rfl z_1 (join _ 0 3 3 rfl z_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
end ShrincsGolfCandidate.S2795.Mean
