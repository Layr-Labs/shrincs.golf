import ShrincsGolfCandidate.S2795.MeanQ96s
set_option debug.skipKernelTC true

/-! Mean direct coverage after 96 signatures: kernel checks of rounds 8, 9, 10, 11, 12, 13. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
namespace Q96
theorem c8_3 : allR 29 68 (fR 96 596 Gs Rs 8) = true := by decide +kernel
theorem c8_2 : allR 16 13 (fR 96 596 Gs Rs 8) = true := by decide +kernel
theorem c8_1 : allR 7 9 (fR 96 596 Gs Rs 8) = true := by decide +kernel
theorem c8_0 : allR 0 7 (fR 96 596 Gs Rs 8) = true := by decide +kernel
theorem c8 : all 97 (fR 96 596 Gs Rs 8) = true := (join _ 29 68 97 rfl c8_3 (join _ 16 13 29 rfl c8_2 (join _ 7 9 16 rfl c8_1 (join _ 0 7 7 rfl c8_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c9_3 : allR 29 68 (fR 96 596 Gs Rs 9) = true := by decide +kernel
theorem c9_2 : allR 16 13 (fR 96 596 Gs Rs 9) = true := by decide +kernel
theorem c9_1 : allR 7 9 (fR 96 596 Gs Rs 9) = true := by decide +kernel
theorem c9_0 : allR 0 7 (fR 96 596 Gs Rs 9) = true := by decide +kernel
theorem c9 : all 97 (fR 96 596 Gs Rs 9) = true := (join _ 29 68 97 rfl c9_3 (join _ 16 13 29 rfl c9_2 (join _ 7 9 16 rfl c9_1 (join _ 0 7 7 rfl c9_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c10_3 : allR 29 68 (fR 96 596 Gs Rs 10) = true := by decide +kernel
theorem c10_2 : allR 16 13 (fR 96 596 Gs Rs 10) = true := by decide +kernel
theorem c10_1 : allR 7 9 (fR 96 596 Gs Rs 10) = true := by decide +kernel
theorem c10_0 : allR 0 7 (fR 96 596 Gs Rs 10) = true := by decide +kernel
theorem c10 : all 97 (fR 96 596 Gs Rs 10) = true := (join _ 29 68 97 rfl c10_3 (join _ 16 13 29 rfl c10_2 (join _ 7 9 16 rfl c10_1 (join _ 0 7 7 rfl c10_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c11_3 : allR 29 68 (fR 96 596 Gs Rs 11) = true := by decide +kernel
theorem c11_2 : allR 16 13 (fR 96 596 Gs Rs 11) = true := by decide +kernel
theorem c11_1 : allR 7 9 (fR 96 596 Gs Rs 11) = true := by decide +kernel
theorem c11_0 : allR 0 7 (fR 96 596 Gs Rs 11) = true := by decide +kernel
theorem c11 : all 97 (fR 96 596 Gs Rs 11) = true := (join _ 29 68 97 rfl c11_3 (join _ 16 13 29 rfl c11_2 (join _ 7 9 16 rfl c11_1 (join _ 0 7 7 rfl c11_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c12_3 : allR 29 68 (fR 96 596 Gs Rs 12) = true := by decide +kernel
theorem c12_2 : allR 16 13 (fR 96 596 Gs Rs 12) = true := by decide +kernel
theorem c12_1 : allR 7 9 (fR 96 596 Gs Rs 12) = true := by decide +kernel
theorem c12_0 : allR 0 7 (fR 96 596 Gs Rs 12) = true := by decide +kernel
theorem c12 : all 97 (fR 96 596 Gs Rs 12) = true := (join _ 29 68 97 rfl c12_3 (join _ 16 13 29 rfl c12_2 (join _ 7 9 16 rfl c12_1 (join _ 0 7 7 rfl c12_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
theorem c13_3 : allR 29 68 (fR 96 596 Gs Rs 13) = true := by decide +kernel
theorem c13_2 : allR 16 13 (fR 96 596 Gs Rs 13) = true := by decide +kernel
theorem c13_1 : allR 7 9 (fR 96 596 Gs Rs 13) = true := by decide +kernel
theorem c13_0 : allR 0 7 (fR 96 596 Gs Rs 13) = true := by decide +kernel
theorem c13 : all 97 (fR 96 596 Gs Rs 13) = true := (join _ 29 68 97 rfl c13_3 (join _ 16 13 29 rfl c13_2 (join _ 7 9 16 rfl c13_1 (join _ 0 7 7 rfl c13_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
end Q96
end ShrincsGolfCandidate.S2795.Mean
