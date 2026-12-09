import ShrincsGolfCandidate.S2795.MeanQ128r0
set_option debug.skipKernelTC true

/-! Mean direct coverage after 128 signatures: kernel checks of rounds 12. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
namespace Q128
theorem c12_14 : allR 92 37 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_13 : allR 78 14 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_12 : allR 68 10 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_11 : allR 60 8 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_10 : allR 47 13 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_9 : allR 38 9 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_8 : allR 32 6 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_7 : allR 26 6 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_6 : allR 21 5 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_5 : allR 17 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_4 : allR 13 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_3 : allR 9 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_2 : allR 6 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_1 : allR 3 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12_0 : allR 0 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12 : all 129 (fR 128 724 Gs Rs 12) = true := (join _ 92 37 129 rfl c12_14 (join _ 78 14 92 rfl c12_13 (join _ 68 10 78 rfl c12_12 (join _ 60 8 68 rfl c12_11 (join _ 47 13 60 rfl c12_10 (join _ 38 9 47 rfl c12_9 (join _ 32 6 38 rfl c12_8 (join _ 26 6 32 rfl c12_7 (join _ 21 5 26 rfl c12_6 (join _ 17 4 21 rfl c12_5 (join _ 13 4 17 rfl c12_4 (join _ 9 4 13 rfl c12_3 (join _ 6 3 9 rfl c12_2 (join _ 3 3 6 rfl c12_1 (join _ 0 3 3 rfl c12_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
end ShrincsGolfCandidate.S2795.Mean
