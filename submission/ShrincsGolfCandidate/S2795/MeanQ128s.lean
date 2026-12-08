import ShrincsGolfCandidate.S2795.MeanSplit
set_option debug.skipKernelTC true

/-! Mean direct coverage after 128 signatures: kernel checks of slot sizes and the last round. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
namespace Q128
meanLoad 128 724
meanFin 128 724
theorem mG : ckM 128 724 Gs = true := by decide +kernel
theorem mR : ckM 128 724 Rs = true := by decide +kernel
theorem s_14 : allR 92 37 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_13 : allR 78 14 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_12 : allR 68 10 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_11 : allR 60 8 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_10 : allR 47 13 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_9 : allR 38 9 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_8 : allR 32 6 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_7 : allR 26 6 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_6 : allR 21 5 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_5 : allR 17 4 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_4 : allR 13 4 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_3 : allR 9 4 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_2 : allR 6 3 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_1 : allR 3 3 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_0 : allR 0 3 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s : all 129 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := (join _ 92 37 129 rfl s_14 (join _ 78 14 92 rfl s_13 (join _ 68 10 78 rfl s_12 (join _ 60 8 68 rfl s_11 (join _ 47 13 60 rfl s_10 (join _ 38 9 47 rfl s_9 (join _ 32 6 38 rfl s_8 (join _ 26 6 32 rfl s_7 (join _ 21 5 26 rfl s_6 (join _ 17 4 21 rfl s_5 (join _ 13 4 17 rfl s_4 (join _ 9 4 13 rfl s_3 (join _ 6 3 9 rfl s_2 (join _ 3 3 6 rfl s_1 (join _ 0 3 3 rfl s_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
end ShrincsGolfCandidate.S2795.Mean
