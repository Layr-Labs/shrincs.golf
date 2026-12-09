import ShrincsGolfCandidate.S2795.MeanQ128r4
set_option debug.skipKernelTC true

/-! Mean direct coverage after 128 signatures: kernel checks of rounds 8. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
namespace Q128
theorem c8_14 : allR 92 37 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_13 : allR 78 14 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_12 : allR 68 10 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_11 : allR 60 8 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_10 : allR 47 13 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_9 : allR 38 9 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_8 : allR 32 6 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_7 : allR 26 6 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_6 : allR 21 5 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_5 : allR 17 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_4 : allR 13 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_3 : allR 9 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_2 : allR 6 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_1 : allR 3 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8_0 : allR 0 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8 : all 129 (fR 128 724 Gs Rs 8) = true := (join _ 92 37 129 rfl c8_14 (join _ 78 14 92 rfl c8_13 (join _ 68 10 78 rfl c8_12 (join _ 60 8 68 rfl c8_11 (join _ 47 13 60 rfl c8_10 (join _ 38 9 47 rfl c8_9 (join _ 32 6 38 rfl c8_8 (join _ 26 6 32 rfl c8_7 (join _ 21 5 26 rfl c8_6 (join _ 17 4 21 rfl c8_5 (join _ 13 4 17 rfl c8_4 (join _ 9 4 13 rfl c8_3 (join _ 6 3 9 rfl c8_2 (join _ 3 3 6 rfl c8_1 (join _ 0 3 3 rfl c8_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
end ShrincsGolfCandidate.S2795.Mean
