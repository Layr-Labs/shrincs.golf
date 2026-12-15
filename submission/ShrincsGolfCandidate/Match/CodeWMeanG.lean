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
private theorem s_14 : allR 92 37 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_13 : allR 78 14 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_12 : allR 68 10 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_11 : allR 60 8 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_10 : allR 47 13 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_9 : allR 38 9 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_8 : allR 32 6 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_7 : allR 26 6 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_6 : allR 21 5 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_5 : allR 17 4 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_4 : allR 13 4 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_3 : allR 9 4 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_2 : allR 6 3 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_1 : allR 3 3 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
private theorem s_0 : allR 0 3 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := by decide +kernel
theorem s : all 129 (fS 724 160 128 l14 (gr Gs 14) (gr Rs 14)) = true := (join _ 92 37 129 rfl s_14 (join _ 78 14 92 rfl s_13 (join _ 68 10 78 rfl s_12 (join _ 60 8 68 rfl s_11 (join _ 47 13 60 rfl s_10 (join _ 38 9 47 rfl s_9 (join _ 32 6 38 rfl s_8 (join _ 26 6 32 rfl s_7 (join _ 21 5 26 rfl s_6 (join _ 17 4 21 rfl s_5 (join _ 13 4 17 rfl s_4 (join _ 9 4 13 rfl s_3 (join _ 6 3 9 rfl s_2 (join _ 3 3 6 rfl s_1 (join _ 0 3 3 rfl s_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))
end Q128
namespace Q128
private theorem c13_42 : allR 121 8 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_41 : allR 113 8 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_40 : allR 105 8 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_39 : allR 99 6 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_38 : allR 93 6 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_37 : allR 89 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_36 : allR 85 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_35 : allR 81 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_34 : allR 77 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_33 : allR 73 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_32 : allR 69 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_31 : allR 65 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_30 : allR 61 4 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_29 : allR 58 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_28 : allR 55 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_27 : allR 52 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_26 : allR 49 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_25 : allR 46 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_24 : allR 43 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_23 : allR 40 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_22 : allR 37 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_21 : allR 34 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_20 : allR 31 3 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_19 : allR 29 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_18 : allR 27 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_17 : allR 25 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_16 : allR 23 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_15 : allR 21 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_14 : allR 19 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_13 : allR 17 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_12 : allR 15 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_11 : allR 13 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_10 : allR 11 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_9 : allR 9 2 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_8 : allR 8 1 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_7 : allR 7 1 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_6 : allR 6 1 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_5 : allR 5 1 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_4 : allR 4 1 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_3 : allR 3 1 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_2 : allR 2 1 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_1 : allR 1 1 (fR 128 724 Gs Rs 13) = true := by decide +kernel
private theorem c13_0 : allR 0 1 (fR 128 724 Gs Rs 13) = true := by decide +kernel
theorem c13 : all 129 (fR 128 724 Gs Rs 13) = true := (join _ 121 8 129 rfl c13_42 (join _ 113 8 121 rfl c13_41 (join _ 105 8 113 rfl c13_40 (join _ 99 6 105 rfl c13_39 (join _ 93 6 99 rfl c13_38 (join _ 89 4 93 rfl c13_37 (join _ 85 4 89 rfl c13_36 (join _ 81 4 85 rfl c13_35 (join _ 77 4 81 rfl c13_34 (join _ 73 4 77 rfl c13_33 (join _ 69 4 73 rfl c13_32 (join _ 65 4 69 rfl c13_31 (join _ 61 4 65 rfl c13_30 (join _ 58 3 61 rfl c13_29 (join _ 55 3 58 rfl c13_28 (join _ 52 3 55 rfl c13_27 (join _ 49 3 52 rfl c13_26 (join _ 46 3 49 rfl c13_25 (join _ 43 3 46 rfl c13_24 (join _ 40 3 43 rfl c13_23 (join _ 37 3 40 rfl c13_22 (join _ 34 3 37 rfl c13_21 (join _ 31 3 34 rfl c13_20 (join _ 29 2 31 rfl c13_19 (join _ 27 2 29 rfl c13_18 (join _ 25 2 27 rfl c13_17 (join _ 23 2 25 rfl c13_16 (join _ 21 2 23 rfl c13_15 (join _ 19 2 21 rfl c13_14 (join _ 17 2 19 rfl c13_13 (join _ 15 2 17 rfl c13_12 (join _ 13 2 15 rfl c13_11 (join _ 11 2 13 rfl c13_10 (join _ 9 2 11 rfl c13_9 (join _ 8 1 9 rfl c13_8 (join _ 7 1 8 rfl c13_7 (join _ 6 1 7 rfl c13_6 (join _ 5 1 6 rfl c13_5 (join _ 4 1 5 rfl c13_4 (join _ 3 1 4 rfl c13_3 (join _ 2 1 3 rfl c13_2 (join _ 1 1 2 rfl c13_1 (join _ 0 1 1 rfl c13_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c12_42 : allR 121 8 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_41 : allR 113 8 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_40 : allR 105 8 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_39 : allR 99 6 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_38 : allR 93 6 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_37 : allR 89 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_36 : allR 85 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_35 : allR 81 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_34 : allR 77 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_33 : allR 73 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_32 : allR 69 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_31 : allR 65 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_30 : allR 61 4 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_29 : allR 58 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_28 : allR 55 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_27 : allR 52 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_26 : allR 49 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_25 : allR 46 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_24 : allR 43 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_23 : allR 40 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_22 : allR 37 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_21 : allR 34 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_20 : allR 31 3 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_19 : allR 29 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_18 : allR 27 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_17 : allR 25 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_16 : allR 23 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_15 : allR 21 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_14 : allR 19 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_13 : allR 17 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_12 : allR 15 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_11 : allR 13 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_10 : allR 11 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_9 : allR 9 2 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_8 : allR 8 1 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_7 : allR 7 1 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_6 : allR 6 1 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_5 : allR 5 1 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_4 : allR 4 1 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_3 : allR 3 1 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_2 : allR 2 1 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_1 : allR 1 1 (fR 128 724 Gs Rs 12) = true := by decide +kernel
private theorem c12_0 : allR 0 1 (fR 128 724 Gs Rs 12) = true := by decide +kernel
theorem c12 : all 129 (fR 128 724 Gs Rs 12) = true := (join _ 121 8 129 rfl c12_42 (join _ 113 8 121 rfl c12_41 (join _ 105 8 113 rfl c12_40 (join _ 99 6 105 rfl c12_39 (join _ 93 6 99 rfl c12_38 (join _ 89 4 93 rfl c12_37 (join _ 85 4 89 rfl c12_36 (join _ 81 4 85 rfl c12_35 (join _ 77 4 81 rfl c12_34 (join _ 73 4 77 rfl c12_33 (join _ 69 4 73 rfl c12_32 (join _ 65 4 69 rfl c12_31 (join _ 61 4 65 rfl c12_30 (join _ 58 3 61 rfl c12_29 (join _ 55 3 58 rfl c12_28 (join _ 52 3 55 rfl c12_27 (join _ 49 3 52 rfl c12_26 (join _ 46 3 49 rfl c12_25 (join _ 43 3 46 rfl c12_24 (join _ 40 3 43 rfl c12_23 (join _ 37 3 40 rfl c12_22 (join _ 34 3 37 rfl c12_21 (join _ 31 3 34 rfl c12_20 (join _ 29 2 31 rfl c12_19 (join _ 27 2 29 rfl c12_18 (join _ 25 2 27 rfl c12_17 (join _ 23 2 25 rfl c12_16 (join _ 21 2 23 rfl c12_15 (join _ 19 2 21 rfl c12_14 (join _ 17 2 19 rfl c12_13 (join _ 15 2 17 rfl c12_12 (join _ 13 2 15 rfl c12_11 (join _ 11 2 13 rfl c12_10 (join _ 9 2 11 rfl c12_9 (join _ 8 1 9 rfl c12_8 (join _ 7 1 8 rfl c12_7 (join _ 6 1 7 rfl c12_6 (join _ 5 1 6 rfl c12_5 (join _ 4 1 5 rfl c12_4 (join _ 3 1 4 rfl c12_3 (join _ 2 1 3 rfl c12_2 (join _ 1 1 2 rfl c12_1 (join _ 0 1 1 rfl c12_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c11_42 : allR 121 8 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_41 : allR 113 8 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_40 : allR 105 8 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_39 : allR 99 6 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_38 : allR 93 6 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_37 : allR 89 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_36 : allR 85 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_35 : allR 81 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_34 : allR 77 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_33 : allR 73 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_32 : allR 69 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_31 : allR 65 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_30 : allR 61 4 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_29 : allR 58 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_28 : allR 55 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_27 : allR 52 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_26 : allR 49 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_25 : allR 46 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_24 : allR 43 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_23 : allR 40 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_22 : allR 37 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_21 : allR 34 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_20 : allR 31 3 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_19 : allR 29 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_18 : allR 27 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_17 : allR 25 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_16 : allR 23 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_15 : allR 21 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_14 : allR 19 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_13 : allR 17 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_12 : allR 15 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_11 : allR 13 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_10 : allR 11 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_9 : allR 9 2 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_8 : allR 8 1 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_7 : allR 7 1 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_6 : allR 6 1 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_5 : allR 5 1 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_4 : allR 4 1 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_3 : allR 3 1 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_2 : allR 2 1 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_1 : allR 1 1 (fR 128 724 Gs Rs 11) = true := by decide +kernel
private theorem c11_0 : allR 0 1 (fR 128 724 Gs Rs 11) = true := by decide +kernel
theorem c11 : all 129 (fR 128 724 Gs Rs 11) = true := (join _ 121 8 129 rfl c11_42 (join _ 113 8 121 rfl c11_41 (join _ 105 8 113 rfl c11_40 (join _ 99 6 105 rfl c11_39 (join _ 93 6 99 rfl c11_38 (join _ 89 4 93 rfl c11_37 (join _ 85 4 89 rfl c11_36 (join _ 81 4 85 rfl c11_35 (join _ 77 4 81 rfl c11_34 (join _ 73 4 77 rfl c11_33 (join _ 69 4 73 rfl c11_32 (join _ 65 4 69 rfl c11_31 (join _ 61 4 65 rfl c11_30 (join _ 58 3 61 rfl c11_29 (join _ 55 3 58 rfl c11_28 (join _ 52 3 55 rfl c11_27 (join _ 49 3 52 rfl c11_26 (join _ 46 3 49 rfl c11_25 (join _ 43 3 46 rfl c11_24 (join _ 40 3 43 rfl c11_23 (join _ 37 3 40 rfl c11_22 (join _ 34 3 37 rfl c11_21 (join _ 31 3 34 rfl c11_20 (join _ 29 2 31 rfl c11_19 (join _ 27 2 29 rfl c11_18 (join _ 25 2 27 rfl c11_17 (join _ 23 2 25 rfl c11_16 (join _ 21 2 23 rfl c11_15 (join _ 19 2 21 rfl c11_14 (join _ 17 2 19 rfl c11_13 (join _ 15 2 17 rfl c11_12 (join _ 13 2 15 rfl c11_11 (join _ 11 2 13 rfl c11_10 (join _ 9 2 11 rfl c11_9 (join _ 8 1 9 rfl c11_8 (join _ 7 1 8 rfl c11_7 (join _ 6 1 7 rfl c11_6 (join _ 5 1 6 rfl c11_5 (join _ 4 1 5 rfl c11_4 (join _ 3 1 4 rfl c11_3 (join _ 2 1 3 rfl c11_2 (join _ 1 1 2 rfl c11_1 (join _ 0 1 1 rfl c11_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c10_42 : allR 121 8 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_41 : allR 113 8 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_40 : allR 105 8 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_39 : allR 99 6 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_38 : allR 93 6 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_37 : allR 89 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_36 : allR 85 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_35 : allR 81 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_34 : allR 77 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_33 : allR 73 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_32 : allR 69 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_31 : allR 65 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_30 : allR 61 4 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_29 : allR 58 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_28 : allR 55 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_27 : allR 52 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_26 : allR 49 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_25 : allR 46 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_24 : allR 43 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_23 : allR 40 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_22 : allR 37 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_21 : allR 34 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_20 : allR 31 3 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_19 : allR 29 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_18 : allR 27 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_17 : allR 25 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_16 : allR 23 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_15 : allR 21 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_14 : allR 19 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_13 : allR 17 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_12 : allR 15 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_11 : allR 13 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_10 : allR 11 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_9 : allR 9 2 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_8 : allR 8 1 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_7 : allR 7 1 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_6 : allR 6 1 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_5 : allR 5 1 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_4 : allR 4 1 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_3 : allR 3 1 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_2 : allR 2 1 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_1 : allR 1 1 (fR 128 724 Gs Rs 10) = true := by decide +kernel
private theorem c10_0 : allR 0 1 (fR 128 724 Gs Rs 10) = true := by decide +kernel
theorem c10 : all 129 (fR 128 724 Gs Rs 10) = true := (join _ 121 8 129 rfl c10_42 (join _ 113 8 121 rfl c10_41 (join _ 105 8 113 rfl c10_40 (join _ 99 6 105 rfl c10_39 (join _ 93 6 99 rfl c10_38 (join _ 89 4 93 rfl c10_37 (join _ 85 4 89 rfl c10_36 (join _ 81 4 85 rfl c10_35 (join _ 77 4 81 rfl c10_34 (join _ 73 4 77 rfl c10_33 (join _ 69 4 73 rfl c10_32 (join _ 65 4 69 rfl c10_31 (join _ 61 4 65 rfl c10_30 (join _ 58 3 61 rfl c10_29 (join _ 55 3 58 rfl c10_28 (join _ 52 3 55 rfl c10_27 (join _ 49 3 52 rfl c10_26 (join _ 46 3 49 rfl c10_25 (join _ 43 3 46 rfl c10_24 (join _ 40 3 43 rfl c10_23 (join _ 37 3 40 rfl c10_22 (join _ 34 3 37 rfl c10_21 (join _ 31 3 34 rfl c10_20 (join _ 29 2 31 rfl c10_19 (join _ 27 2 29 rfl c10_18 (join _ 25 2 27 rfl c10_17 (join _ 23 2 25 rfl c10_16 (join _ 21 2 23 rfl c10_15 (join _ 19 2 21 rfl c10_14 (join _ 17 2 19 rfl c10_13 (join _ 15 2 17 rfl c10_12 (join _ 13 2 15 rfl c10_11 (join _ 11 2 13 rfl c10_10 (join _ 9 2 11 rfl c10_9 (join _ 8 1 9 rfl c10_8 (join _ 7 1 8 rfl c10_7 (join _ 6 1 7 rfl c10_6 (join _ 5 1 6 rfl c10_5 (join _ 4 1 5 rfl c10_4 (join _ 3 1 4 rfl c10_3 (join _ 2 1 3 rfl c10_2 (join _ 1 1 2 rfl c10_1 (join _ 0 1 1 rfl c10_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c9_42 : allR 121 8 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_41 : allR 113 8 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_40 : allR 105 8 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_39 : allR 99 6 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_38 : allR 93 6 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_37 : allR 89 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_36 : allR 85 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_35 : allR 81 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_34 : allR 77 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_33 : allR 73 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_32 : allR 69 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_31 : allR 65 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_30 : allR 61 4 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_29 : allR 58 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_28 : allR 55 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_27 : allR 52 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_26 : allR 49 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_25 : allR 46 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_24 : allR 43 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_23 : allR 40 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_22 : allR 37 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_21 : allR 34 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_20 : allR 31 3 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_19 : allR 29 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_18 : allR 27 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_17 : allR 25 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_16 : allR 23 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_15 : allR 21 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_14 : allR 19 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_13 : allR 17 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_12 : allR 15 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_11 : allR 13 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_10 : allR 11 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_9 : allR 9 2 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_8 : allR 8 1 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_7 : allR 7 1 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_6 : allR 6 1 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_5 : allR 5 1 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_4 : allR 4 1 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_3 : allR 3 1 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_2 : allR 2 1 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_1 : allR 1 1 (fR 128 724 Gs Rs 9) = true := by decide +kernel
private theorem c9_0 : allR 0 1 (fR 128 724 Gs Rs 9) = true := by decide +kernel
theorem c9 : all 129 (fR 128 724 Gs Rs 9) = true := (join _ 121 8 129 rfl c9_42 (join _ 113 8 121 rfl c9_41 (join _ 105 8 113 rfl c9_40 (join _ 99 6 105 rfl c9_39 (join _ 93 6 99 rfl c9_38 (join _ 89 4 93 rfl c9_37 (join _ 85 4 89 rfl c9_36 (join _ 81 4 85 rfl c9_35 (join _ 77 4 81 rfl c9_34 (join _ 73 4 77 rfl c9_33 (join _ 69 4 73 rfl c9_32 (join _ 65 4 69 rfl c9_31 (join _ 61 4 65 rfl c9_30 (join _ 58 3 61 rfl c9_29 (join _ 55 3 58 rfl c9_28 (join _ 52 3 55 rfl c9_27 (join _ 49 3 52 rfl c9_26 (join _ 46 3 49 rfl c9_25 (join _ 43 3 46 rfl c9_24 (join _ 40 3 43 rfl c9_23 (join _ 37 3 40 rfl c9_22 (join _ 34 3 37 rfl c9_21 (join _ 31 3 34 rfl c9_20 (join _ 29 2 31 rfl c9_19 (join _ 27 2 29 rfl c9_18 (join _ 25 2 27 rfl c9_17 (join _ 23 2 25 rfl c9_16 (join _ 21 2 23 rfl c9_15 (join _ 19 2 21 rfl c9_14 (join _ 17 2 19 rfl c9_13 (join _ 15 2 17 rfl c9_12 (join _ 13 2 15 rfl c9_11 (join _ 11 2 13 rfl c9_10 (join _ 9 2 11 rfl c9_9 (join _ 8 1 9 rfl c9_8 (join _ 7 1 8 rfl c9_7 (join _ 6 1 7 rfl c9_6 (join _ 5 1 6 rfl c9_5 (join _ 4 1 5 rfl c9_4 (join _ 3 1 4 rfl c9_3 (join _ 2 1 3 rfl c9_2 (join _ 1 1 2 rfl c9_1 (join _ 0 1 1 rfl c9_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c8_42 : allR 121 8 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_41 : allR 113 8 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_40 : allR 105 8 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_39 : allR 99 6 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_38 : allR 93 6 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_37 : allR 89 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_36 : allR 85 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_35 : allR 81 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_34 : allR 77 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_33 : allR 73 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_32 : allR 69 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_31 : allR 65 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_30 : allR 61 4 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_29 : allR 58 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_28 : allR 55 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_27 : allR 52 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_26 : allR 49 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_25 : allR 46 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_24 : allR 43 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_23 : allR 40 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_22 : allR 37 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_21 : allR 34 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_20 : allR 31 3 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_19 : allR 29 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_18 : allR 27 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_17 : allR 25 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_16 : allR 23 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_15 : allR 21 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_14 : allR 19 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_13 : allR 17 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_12 : allR 15 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_11 : allR 13 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_10 : allR 11 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_9 : allR 9 2 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_8 : allR 8 1 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_7 : allR 7 1 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_6 : allR 6 1 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_5 : allR 5 1 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_4 : allR 4 1 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_3 : allR 3 1 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_2 : allR 2 1 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_1 : allR 1 1 (fR 128 724 Gs Rs 8) = true := by decide +kernel
private theorem c8_0 : allR 0 1 (fR 128 724 Gs Rs 8) = true := by decide +kernel
theorem c8 : all 129 (fR 128 724 Gs Rs 8) = true := (join _ 121 8 129 rfl c8_42 (join _ 113 8 121 rfl c8_41 (join _ 105 8 113 rfl c8_40 (join _ 99 6 105 rfl c8_39 (join _ 93 6 99 rfl c8_38 (join _ 89 4 93 rfl c8_37 (join _ 85 4 89 rfl c8_36 (join _ 81 4 85 rfl c8_35 (join _ 77 4 81 rfl c8_34 (join _ 73 4 77 rfl c8_33 (join _ 69 4 73 rfl c8_32 (join _ 65 4 69 rfl c8_31 (join _ 61 4 65 rfl c8_30 (join _ 58 3 61 rfl c8_29 (join _ 55 3 58 rfl c8_28 (join _ 52 3 55 rfl c8_27 (join _ 49 3 52 rfl c8_26 (join _ 46 3 49 rfl c8_25 (join _ 43 3 46 rfl c8_24 (join _ 40 3 43 rfl c8_23 (join _ 37 3 40 rfl c8_22 (join _ 34 3 37 rfl c8_21 (join _ 31 3 34 rfl c8_20 (join _ 29 2 31 rfl c8_19 (join _ 27 2 29 rfl c8_18 (join _ 25 2 27 rfl c8_17 (join _ 23 2 25 rfl c8_16 (join _ 21 2 23 rfl c8_15 (join _ 19 2 21 rfl c8_14 (join _ 17 2 19 rfl c8_13 (join _ 15 2 17 rfl c8_12 (join _ 13 2 15 rfl c8_11 (join _ 11 2 13 rfl c8_10 (join _ 9 2 11 rfl c8_9 (join _ 8 1 9 rfl c8_8 (join _ 7 1 8 rfl c8_7 (join _ 6 1 7 rfl c8_6 (join _ 5 1 6 rfl c8_5 (join _ 4 1 5 rfl c8_4 (join _ 3 1 4 rfl c8_3 (join _ 2 1 3 rfl c8_2 (join _ 1 1 2 rfl c8_1 (join _ 0 1 1 rfl c8_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c7_42 : allR 121 8 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_41 : allR 113 8 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_40 : allR 105 8 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_39 : allR 99 6 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_38 : allR 93 6 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_37 : allR 89 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_36 : allR 85 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_35 : allR 81 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_34 : allR 77 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_33 : allR 73 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_32 : allR 69 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_31 : allR 65 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_30 : allR 61 4 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_29 : allR 58 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_28 : allR 55 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_27 : allR 52 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_26 : allR 49 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_25 : allR 46 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_24 : allR 43 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_23 : allR 40 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_22 : allR 37 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_21 : allR 34 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_20 : allR 31 3 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_19 : allR 29 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_18 : allR 27 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_17 : allR 25 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_16 : allR 23 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_15 : allR 21 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_14 : allR 19 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_13 : allR 17 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_12 : allR 15 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_11 : allR 13 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_10 : allR 11 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_9 : allR 9 2 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_8 : allR 8 1 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_7 : allR 7 1 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_6 : allR 6 1 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_5 : allR 5 1 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_4 : allR 4 1 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_3 : allR 3 1 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_2 : allR 2 1 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_1 : allR 1 1 (fR 128 724 Gs Rs 7) = true := by decide +kernel
private theorem c7_0 : allR 0 1 (fR 128 724 Gs Rs 7) = true := by decide +kernel
theorem c7 : all 129 (fR 128 724 Gs Rs 7) = true := (join _ 121 8 129 rfl c7_42 (join _ 113 8 121 rfl c7_41 (join _ 105 8 113 rfl c7_40 (join _ 99 6 105 rfl c7_39 (join _ 93 6 99 rfl c7_38 (join _ 89 4 93 rfl c7_37 (join _ 85 4 89 rfl c7_36 (join _ 81 4 85 rfl c7_35 (join _ 77 4 81 rfl c7_34 (join _ 73 4 77 rfl c7_33 (join _ 69 4 73 rfl c7_32 (join _ 65 4 69 rfl c7_31 (join _ 61 4 65 rfl c7_30 (join _ 58 3 61 rfl c7_29 (join _ 55 3 58 rfl c7_28 (join _ 52 3 55 rfl c7_27 (join _ 49 3 52 rfl c7_26 (join _ 46 3 49 rfl c7_25 (join _ 43 3 46 rfl c7_24 (join _ 40 3 43 rfl c7_23 (join _ 37 3 40 rfl c7_22 (join _ 34 3 37 rfl c7_21 (join _ 31 3 34 rfl c7_20 (join _ 29 2 31 rfl c7_19 (join _ 27 2 29 rfl c7_18 (join _ 25 2 27 rfl c7_17 (join _ 23 2 25 rfl c7_16 (join _ 21 2 23 rfl c7_15 (join _ 19 2 21 rfl c7_14 (join _ 17 2 19 rfl c7_13 (join _ 15 2 17 rfl c7_12 (join _ 13 2 15 rfl c7_11 (join _ 11 2 13 rfl c7_10 (join _ 9 2 11 rfl c7_9 (join _ 8 1 9 rfl c7_8 (join _ 7 1 8 rfl c7_7 (join _ 6 1 7 rfl c7_6 (join _ 5 1 6 rfl c7_5 (join _ 4 1 5 rfl c7_4 (join _ 3 1 4 rfl c7_3 (join _ 2 1 3 rfl c7_2 (join _ 1 1 2 rfl c7_1 (join _ 0 1 1 rfl c7_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
end ShrincsGolfCandidate.CodeW.Mean
