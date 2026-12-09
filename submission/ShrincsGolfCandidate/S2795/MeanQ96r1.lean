import ShrincsGolfCandidate.S2795.MeanQ96r0
set_option debug.skipKernelTC true

/-! Mean direct coverage after 96 signatures: kernel checks of rounds 2, 3, 4, 5, 6, 7. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
namespace Q96
theorem c2_3 : allR 29 68 (fR 96 596 Gs Rs 2) = true := by decide +kernel
theorem c2_2 : allR 16 13 (fR 96 596 Gs Rs 2) = true := by decide +kernel
theorem c2_1 : allR 7 9 (fR 96 596 Gs Rs 2) = true := by decide +kernel
theorem c2_0 : allR 0 7 (fR 96 596 Gs Rs 2) = true := by decide +kernel
theorem c2 : all 97 (fR 96 596 Gs Rs 2) = true := (join _ 29 68 97 rfl c2_3 (join _ 16 13 29 rfl c2_2 (join _ 7 9 16 rfl c2_1 (join _ 0 7 7 rfl c2_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c3_3 : allR 29 68 (fR 96 596 Gs Rs 3) = true := by decide +kernel
theorem c3_2 : allR 16 13 (fR 96 596 Gs Rs 3) = true := by decide +kernel
theorem c3_1 : allR 7 9 (fR 96 596 Gs Rs 3) = true := by decide +kernel
theorem c3_0 : allR 0 7 (fR 96 596 Gs Rs 3) = true := by decide +kernel
theorem c3 : all 97 (fR 96 596 Gs Rs 3) = true := (join _ 29 68 97 rfl c3_3 (join _ 16 13 29 rfl c3_2 (join _ 7 9 16 rfl c3_1 (join _ 0 7 7 rfl c3_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c4_3 : allR 29 68 (fR 96 596 Gs Rs 4) = true := by decide +kernel
theorem c4_2 : allR 16 13 (fR 96 596 Gs Rs 4) = true := by decide +kernel
theorem c4_1 : allR 7 9 (fR 96 596 Gs Rs 4) = true := by decide +kernel
theorem c4_0 : allR 0 7 (fR 96 596 Gs Rs 4) = true := by decide +kernel
theorem c4 : all 97 (fR 96 596 Gs Rs 4) = true := (join _ 29 68 97 rfl c4_3 (join _ 16 13 29 rfl c4_2 (join _ 7 9 16 rfl c4_1 (join _ 0 7 7 rfl c4_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c5_3 : allR 29 68 (fR 96 596 Gs Rs 5) = true := by decide +kernel
theorem c5_2 : allR 16 13 (fR 96 596 Gs Rs 5) = true := by decide +kernel
theorem c5_1 : allR 7 9 (fR 96 596 Gs Rs 5) = true := by decide +kernel
theorem c5_0 : allR 0 7 (fR 96 596 Gs Rs 5) = true := by decide +kernel
theorem c5 : all 97 (fR 96 596 Gs Rs 5) = true := (join _ 29 68 97 rfl c5_3 (join _ 16 13 29 rfl c5_2 (join _ 7 9 16 rfl c5_1 (join _ 0 7 7 rfl c5_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c6_3 : allR 29 68 (fR 96 596 Gs Rs 6) = true := by decide +kernel
theorem c6_2 : allR 16 13 (fR 96 596 Gs Rs 6) = true := by decide +kernel
theorem c6_1 : allR 7 9 (fR 96 596 Gs Rs 6) = true := by decide +kernel
theorem c6_0 : allR 0 7 (fR 96 596 Gs Rs 6) = true := by decide +kernel
theorem c6 : all 97 (fR 96 596 Gs Rs 6) = true := (join _ 29 68 97 rfl c6_3 (join _ 16 13 29 rfl c6_2 (join _ 7 9 16 rfl c6_1 (join _ 0 7 7 rfl c6_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c7_3 : allR 29 68 (fR 96 596 Gs Rs 7) = true := by decide +kernel
theorem c7_2 : allR 16 13 (fR 96 596 Gs Rs 7) = true := by decide +kernel
theorem c7_1 : allR 7 9 (fR 96 596 Gs Rs 7) = true := by decide +kernel
theorem c7_0 : allR 0 7 (fR 96 596 Gs Rs 7) = true := by decide +kernel
theorem c7 : all 97 (fR 96 596 Gs Rs 7) = true := (join _ 29 68 97 rfl c7_3 (join _ 16 13 29 rfl c7_2 (join _ 7 9 16 rfl c7_1 (join _ 0 7 7 rfl c7_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
end Q96
end ShrincsGolfCandidate.S2795.Mean
