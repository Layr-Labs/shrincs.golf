import ShrincsGolfCandidate.S2795.MeanSplit
set_option debug.skipKernelTC true

/-! Mean direct coverage after 96 signatures: kernel checks of slot sizes and the last round. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
namespace Q96
meanLoad 96 596
meanFin 96 596
theorem mG : ckM 96 596 Gs = true := by decide +kernel
theorem mR : ckM 96 596 Rs = true := by decide +kernel
theorem s_3 : allR 29 68 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_2 : allR 16 13 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_1 : allR 7 9 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s_0 : allR 0 7 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s : all 97 (fS 596 160 96 l14 (gr Gs 14) (gr Rs 14)) = true := (join _ 29 68 97 rfl s_3 (join _ 16 13 29 rfl s_2 (join _ 7 9 16 rfl s_1 (join _ 0 7 7 rfl s_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i))))))
end Q96
end ShrincsGolfCandidate.S2795.Mean
