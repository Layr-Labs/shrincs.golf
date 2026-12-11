import ShrincsGolfCandidate.Match.CodeWMeanSplit
/-! Weighted middle code: mean direct coverage after 128 (rounds 13 to 7) signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.CodeW.Mean
open Sheet
namespace Q128
meanLoadW 128 724
meanFinW 128 724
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
namespace Q128
theorem c13_14 : allR 92 37 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_13 : allR 78 14 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_12 : allR 68 10 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_11 : allR 60 8 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_10 : allR 47 13 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_9 : allR 38 9 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_8 : allR 32 6 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_7 : allR 26 6 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_6 : allR 21 5 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_5 : allR 17 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_4 : allR 13 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_3 : allR 9 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_2 : allR 6 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_1 : allR 3 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13_0 : allR 0 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13 : all 129 (fR 128 724 Gs Rs 13) = true := (join _ 92 37 129 rfl c13_14 (join _ 78 14 92 rfl c13_13 (join _ 68 10 78 rfl c13_12 (join _ 60 8 68 rfl c13_11 (join _ 47 13 60 rfl c13_10 (join _ 38 9 47 rfl c13_9 (join _ 32 6 38 rfl c13_8 (join _ 26 6 32 rfl c13_7 (join _ 21 5 26 rfl c13_6 (join _ 17 4 21 rfl c13_5 (join _ 13 4 17 rfl c13_4 (join _ 9 4 13 rfl c13_3 (join _ 6 3 9 rfl c13_2 (join _ 3 3 6 rfl c13_1 (join _ 0 3 3 rfl c13_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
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
namespace Q128
theorem c11_14 : allR 92 37 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_13 : allR 78 14 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_12 : allR 68 10 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_11 : allR 60 8 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_10 : allR 47 13 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_9 : allR 38 9 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_8 : allR 32 6 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_7 : allR 26 6 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_6 : allR 21 5 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_5 : allR 17 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_4 : allR 13 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_3 : allR 9 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_2 : allR 6 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_1 : allR 3 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11_0 : allR 0 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11 : all 129 (fR 128 724 Gs Rs 11) = true := (join _ 92 37 129 rfl c11_14 (join _ 78 14 92 rfl c11_13 (join _ 68 10 78 rfl c11_12 (join _ 60 8 68 rfl c11_11 (join _ 47 13 60 rfl c11_10 (join _ 38 9 47 rfl c11_9 (join _ 32 6 38 rfl c11_8 (join _ 26 6 32 rfl c11_7 (join _ 21 5 26 rfl c11_6 (join _ 17 4 21 rfl c11_5 (join _ 13 4 17 rfl c11_4 (join _ 9 4 13 rfl c11_3 (join _ 6 3 9 rfl c11_2 (join _ 3 3 6 rfl c11_1 (join _ 0 3 3 rfl c11_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
theorem c10_14 : allR 92 37 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_13 : allR 78 14 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_12 : allR 68 10 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_11 : allR 60 8 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_10 : allR 47 13 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_9 : allR 38 9 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_8 : allR 32 6 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_7 : allR 26 6 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_6 : allR 21 5 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_5 : allR 17 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_4 : allR 13 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_3 : allR 9 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_2 : allR 6 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_1 : allR 3 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10_0 : allR 0 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10 : all 129 (fR 128 724 Gs Rs 10) = true := (join _ 92 37 129 rfl c10_14 (join _ 78 14 92 rfl c10_13 (join _ 68 10 78 rfl c10_12 (join _ 60 8 68 rfl c10_11 (join _ 47 13 60 rfl c10_10 (join _ 38 9 47 rfl c10_9 (join _ 32 6 38 rfl c10_8 (join _ 26 6 32 rfl c10_7 (join _ 21 5 26 rfl c10_6 (join _ 17 4 21 rfl c10_5 (join _ 13 4 17 rfl c10_4 (join _ 9 4 13 rfl c10_3 (join _ 6 3 9 rfl c10_2 (join _ 3 3 6 rfl c10_1 (join _ 0 3 3 rfl c10_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
theorem c9_14 : allR 92 37 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_13 : allR 78 14 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_12 : allR 68 10 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_11 : allR 60 8 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_10 : allR 47 13 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_9 : allR 38 9 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_8 : allR 32 6 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_7 : allR 26 6 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_6 : allR 21 5 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_5 : allR 17 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_4 : allR 13 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_3 : allR 9 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_2 : allR 6 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_1 : allR 3 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9_0 : allR 0 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9 : all 129 (fR 128 724 Gs Rs 9) = true := (join _ 92 37 129 rfl c9_14 (join _ 78 14 92 rfl c9_13 (join _ 68 10 78 rfl c9_12 (join _ 60 8 68 rfl c9_11 (join _ 47 13 60 rfl c9_10 (join _ 38 9 47 rfl c9_9 (join _ 32 6 38 rfl c9_8 (join _ 26 6 32 rfl c9_7 (join _ 21 5 26 rfl c9_6 (join _ 17 4 21 rfl c9_5 (join _ 13 4 17 rfl c9_4 (join _ 9 4 13 rfl c9_3 (join _ 6 3 9 rfl c9_2 (join _ 3 3 6 rfl c9_1 (join _ 0 3 3 rfl c9_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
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
namespace Q128
theorem c7_14 : allR 92 37 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_13 : allR 78 14 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_12 : allR 68 10 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_11 : allR 60 8 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_10 : allR 47 13 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_9 : allR 38 9 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_8 : allR 32 6 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_7 : allR 26 6 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_6 : allR 21 5 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_5 : allR 17 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_4 : allR 13 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_3 : allR 9 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_2 : allR 6 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_1 : allR 3 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7_0 : allR 0 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7 : all 129 (fR 128 724 Gs Rs 7) = true := (join _ 92 37 129 rfl c7_14 (join _ 78 14 92 rfl c7_13 (join _ 68 10 78 rfl c7_12 (join _ 60 8 68 rfl c7_11 (join _ 47 13 60 rfl c7_10 (join _ 38 9 47 rfl c7_9 (join _ 32 6 38 rfl c7_8 (join _ 26 6 32 rfl c7_7 (join _ 21 5 26 rfl c7_6 (join _ 17 4 21 rfl c7_5 (join _ 13 4 17 rfl c7_4 (join _ 9 4 13 rfl c7_3 (join _ 6 3 9 rfl c7_2 (join _ 3 3 6 rfl c7_1 (join _ 0 3 3 rfl c7_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
end ShrincsGolfCandidate.CodeW.Mean
