import ShrincsGolfCandidate.S2795.MeanQ96r1
set_option debug.skipKernelTC true

/-! Mean direct coverage after 96 signatures: kernel checks of rounds 1, 0. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
namespace Q96
theorem c1_3 : allR 29 68 (fR 96 596 Gs Rs 1) = true := by decide +kernel
theorem c1_2 : allR 16 13 (fR 96 596 Gs Rs 1) = true := by decide +kernel
theorem c1_1 : allR 7 9 (fR 96 596 Gs Rs 1) = true := by decide +kernel
theorem c1_0 : allR 0 7 (fR 96 596 Gs Rs 1) = true := by decide +kernel
theorem c1 : all 97 (fR 96 596 Gs Rs 1) = true := (join _ 29 68 97 rfl c1_3 (join _ 16 13 29 rfl c1_2 (join _ 7 9 16 rfl c1_1 (join _ 0 7 7 rfl c1_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem z_3 : allR 29 68 (fZ 96 596 Gs Rs Cs) = true := by decide +kernel
theorem z_2 : allR 16 13 (fZ 96 596 Gs Rs Cs) = true := by decide +kernel
theorem z_1 : allR 7 9 (fZ 96 596 Gs Rs Cs) = true := by decide +kernel
theorem z_0 : allR 0 7 (fZ 96 596 Gs Rs Cs) = true := by decide +kernel
theorem z : all 97 (fZ 96 596 Gs Rs Cs) = true := (join _ 29 68 97 rfl z_3 (join _ 16 13 29 rfl z_2 (join _ 7 9 16 rfl z_1 (join _ 0 7 7 rfl z_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
end Q96
end ShrincsGolfCandidate.S2795.Mean
