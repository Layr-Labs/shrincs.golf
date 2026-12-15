import ShrincsGolfCandidate.Match.CodeWMeanG
/-! Weighted middle code: mean direct coverage after 128 (rounds 6 to 0) signatures: kernel checks. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.CodeW.Mean
open Sheet
namespace Q128
private theorem c6_42 : allR 121 8 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_41 : allR 113 8 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_40 : allR 105 8 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_39 : allR 99 6 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_38 : allR 93 6 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_37 : allR 89 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_36 : allR 85 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_35 : allR 81 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_34 : allR 77 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_33 : allR 73 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_32 : allR 69 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_31 : allR 65 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_30 : allR 61 4 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_29 : allR 58 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_28 : allR 55 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_27 : allR 52 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_26 : allR 49 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_25 : allR 46 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_24 : allR 43 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_23 : allR 40 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_22 : allR 37 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_21 : allR 34 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_20 : allR 31 3 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_19 : allR 29 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_18 : allR 27 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_17 : allR 25 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_16 : allR 23 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_15 : allR 21 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_14 : allR 19 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_13 : allR 17 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_12 : allR 15 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_11 : allR 13 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_10 : allR 11 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_9 : allR 9 2 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_8 : allR 8 1 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_7 : allR 7 1 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_6 : allR 6 1 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_5 : allR 5 1 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_4 : allR 4 1 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_3 : allR 3 1 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_2 : allR 2 1 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_1 : allR 1 1 (fR 128 724 Gs Rs 6) = true := by decide +kernel
private theorem c6_0 : allR 0 1 (fR 128 724 Gs Rs 6) = true := by decide +kernel
theorem c6 : all 129 (fR 128 724 Gs Rs 6) = true := (join _ 121 8 129 rfl c6_42 (join _ 113 8 121 rfl c6_41 (join _ 105 8 113 rfl c6_40 (join _ 99 6 105 rfl c6_39 (join _ 93 6 99 rfl c6_38 (join _ 89 4 93 rfl c6_37 (join _ 85 4 89 rfl c6_36 (join _ 81 4 85 rfl c6_35 (join _ 77 4 81 rfl c6_34 (join _ 73 4 77 rfl c6_33 (join _ 69 4 73 rfl c6_32 (join _ 65 4 69 rfl c6_31 (join _ 61 4 65 rfl c6_30 (join _ 58 3 61 rfl c6_29 (join _ 55 3 58 rfl c6_28 (join _ 52 3 55 rfl c6_27 (join _ 49 3 52 rfl c6_26 (join _ 46 3 49 rfl c6_25 (join _ 43 3 46 rfl c6_24 (join _ 40 3 43 rfl c6_23 (join _ 37 3 40 rfl c6_22 (join _ 34 3 37 rfl c6_21 (join _ 31 3 34 rfl c6_20 (join _ 29 2 31 rfl c6_19 (join _ 27 2 29 rfl c6_18 (join _ 25 2 27 rfl c6_17 (join _ 23 2 25 rfl c6_16 (join _ 21 2 23 rfl c6_15 (join _ 19 2 21 rfl c6_14 (join _ 17 2 19 rfl c6_13 (join _ 15 2 17 rfl c6_12 (join _ 13 2 15 rfl c6_11 (join _ 11 2 13 rfl c6_10 (join _ 9 2 11 rfl c6_9 (join _ 8 1 9 rfl c6_8 (join _ 7 1 8 rfl c6_7 (join _ 6 1 7 rfl c6_6 (join _ 5 1 6 rfl c6_5 (join _ 4 1 5 rfl c6_4 (join _ 3 1 4 rfl c6_3 (join _ 2 1 3 rfl c6_2 (join _ 1 1 2 rfl c6_1 (join _ 0 1 1 rfl c6_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c5_42 : allR 121 8 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_41 : allR 113 8 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_40 : allR 105 8 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_39 : allR 99 6 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_38 : allR 93 6 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_37 : allR 89 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_36 : allR 85 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_35 : allR 81 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_34 : allR 77 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_33 : allR 73 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_32 : allR 69 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_31 : allR 65 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_30 : allR 61 4 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_29 : allR 58 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_28 : allR 55 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_27 : allR 52 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_26 : allR 49 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_25 : allR 46 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_24 : allR 43 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_23 : allR 40 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_22 : allR 37 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_21 : allR 34 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_20 : allR 31 3 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_19 : allR 29 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_18 : allR 27 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_17 : allR 25 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_16 : allR 23 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_15 : allR 21 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_14 : allR 19 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_13 : allR 17 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_12 : allR 15 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_11 : allR 13 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_10 : allR 11 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_9 : allR 9 2 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_8 : allR 8 1 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_7 : allR 7 1 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_6 : allR 6 1 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_5 : allR 5 1 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_4 : allR 4 1 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_3 : allR 3 1 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_2 : allR 2 1 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_1 : allR 1 1 (fR 128 724 Gs Rs 5) = true := by decide +kernel
private theorem c5_0 : allR 0 1 (fR 128 724 Gs Rs 5) = true := by decide +kernel
theorem c5 : all 129 (fR 128 724 Gs Rs 5) = true := (join _ 121 8 129 rfl c5_42 (join _ 113 8 121 rfl c5_41 (join _ 105 8 113 rfl c5_40 (join _ 99 6 105 rfl c5_39 (join _ 93 6 99 rfl c5_38 (join _ 89 4 93 rfl c5_37 (join _ 85 4 89 rfl c5_36 (join _ 81 4 85 rfl c5_35 (join _ 77 4 81 rfl c5_34 (join _ 73 4 77 rfl c5_33 (join _ 69 4 73 rfl c5_32 (join _ 65 4 69 rfl c5_31 (join _ 61 4 65 rfl c5_30 (join _ 58 3 61 rfl c5_29 (join _ 55 3 58 rfl c5_28 (join _ 52 3 55 rfl c5_27 (join _ 49 3 52 rfl c5_26 (join _ 46 3 49 rfl c5_25 (join _ 43 3 46 rfl c5_24 (join _ 40 3 43 rfl c5_23 (join _ 37 3 40 rfl c5_22 (join _ 34 3 37 rfl c5_21 (join _ 31 3 34 rfl c5_20 (join _ 29 2 31 rfl c5_19 (join _ 27 2 29 rfl c5_18 (join _ 25 2 27 rfl c5_17 (join _ 23 2 25 rfl c5_16 (join _ 21 2 23 rfl c5_15 (join _ 19 2 21 rfl c5_14 (join _ 17 2 19 rfl c5_13 (join _ 15 2 17 rfl c5_12 (join _ 13 2 15 rfl c5_11 (join _ 11 2 13 rfl c5_10 (join _ 9 2 11 rfl c5_9 (join _ 8 1 9 rfl c5_8 (join _ 7 1 8 rfl c5_7 (join _ 6 1 7 rfl c5_6 (join _ 5 1 6 rfl c5_5 (join _ 4 1 5 rfl c5_4 (join _ 3 1 4 rfl c5_3 (join _ 2 1 3 rfl c5_2 (join _ 1 1 2 rfl c5_1 (join _ 0 1 1 rfl c5_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c4_42 : allR 121 8 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_41 : allR 113 8 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_40 : allR 105 8 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_39 : allR 99 6 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_38 : allR 93 6 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_37 : allR 89 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_36 : allR 85 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_35 : allR 81 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_34 : allR 77 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_33 : allR 73 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_32 : allR 69 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_31 : allR 65 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_30 : allR 61 4 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_29 : allR 58 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_28 : allR 55 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_27 : allR 52 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_26 : allR 49 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_25 : allR 46 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_24 : allR 43 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_23 : allR 40 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_22 : allR 37 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_21 : allR 34 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_20 : allR 31 3 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_19 : allR 29 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_18 : allR 27 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_17 : allR 25 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_16 : allR 23 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_15 : allR 21 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_14 : allR 19 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_13 : allR 17 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_12 : allR 15 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_11 : allR 13 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_10 : allR 11 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_9 : allR 9 2 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_8 : allR 8 1 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_7 : allR 7 1 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_6 : allR 6 1 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_5 : allR 5 1 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_4 : allR 4 1 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_3 : allR 3 1 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_2 : allR 2 1 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_1 : allR 1 1 (fR 128 724 Gs Rs 4) = true := by decide +kernel
private theorem c4_0 : allR 0 1 (fR 128 724 Gs Rs 4) = true := by decide +kernel
theorem c4 : all 129 (fR 128 724 Gs Rs 4) = true := (join _ 121 8 129 rfl c4_42 (join _ 113 8 121 rfl c4_41 (join _ 105 8 113 rfl c4_40 (join _ 99 6 105 rfl c4_39 (join _ 93 6 99 rfl c4_38 (join _ 89 4 93 rfl c4_37 (join _ 85 4 89 rfl c4_36 (join _ 81 4 85 rfl c4_35 (join _ 77 4 81 rfl c4_34 (join _ 73 4 77 rfl c4_33 (join _ 69 4 73 rfl c4_32 (join _ 65 4 69 rfl c4_31 (join _ 61 4 65 rfl c4_30 (join _ 58 3 61 rfl c4_29 (join _ 55 3 58 rfl c4_28 (join _ 52 3 55 rfl c4_27 (join _ 49 3 52 rfl c4_26 (join _ 46 3 49 rfl c4_25 (join _ 43 3 46 rfl c4_24 (join _ 40 3 43 rfl c4_23 (join _ 37 3 40 rfl c4_22 (join _ 34 3 37 rfl c4_21 (join _ 31 3 34 rfl c4_20 (join _ 29 2 31 rfl c4_19 (join _ 27 2 29 rfl c4_18 (join _ 25 2 27 rfl c4_17 (join _ 23 2 25 rfl c4_16 (join _ 21 2 23 rfl c4_15 (join _ 19 2 21 rfl c4_14 (join _ 17 2 19 rfl c4_13 (join _ 15 2 17 rfl c4_12 (join _ 13 2 15 rfl c4_11 (join _ 11 2 13 rfl c4_10 (join _ 9 2 11 rfl c4_9 (join _ 8 1 9 rfl c4_8 (join _ 7 1 8 rfl c4_7 (join _ 6 1 7 rfl c4_6 (join _ 5 1 6 rfl c4_5 (join _ 4 1 5 rfl c4_4 (join _ 3 1 4 rfl c4_3 (join _ 2 1 3 rfl c4_2 (join _ 1 1 2 rfl c4_1 (join _ 0 1 1 rfl c4_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c3_42 : allR 121 8 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_41 : allR 113 8 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_40 : allR 105 8 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_39 : allR 99 6 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_38 : allR 93 6 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_37 : allR 89 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_36 : allR 85 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_35 : allR 81 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_34 : allR 77 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_33 : allR 73 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_32 : allR 69 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_31 : allR 65 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_30 : allR 61 4 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_29 : allR 58 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_28 : allR 55 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_27 : allR 52 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_26 : allR 49 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_25 : allR 46 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_24 : allR 43 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_23 : allR 40 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_22 : allR 37 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_21 : allR 34 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_20 : allR 31 3 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_19 : allR 29 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_18 : allR 27 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_17 : allR 25 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_16 : allR 23 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_15 : allR 21 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_14 : allR 19 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_13 : allR 17 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_12 : allR 15 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_11 : allR 13 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_10 : allR 11 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_9 : allR 9 2 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_8 : allR 8 1 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_7 : allR 7 1 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_6 : allR 6 1 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_5 : allR 5 1 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_4 : allR 4 1 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_3 : allR 3 1 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_2 : allR 2 1 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_1 : allR 1 1 (fR 128 724 Gs Rs 3) = true := by decide +kernel
private theorem c3_0 : allR 0 1 (fR 128 724 Gs Rs 3) = true := by decide +kernel
theorem c3 : all 129 (fR 128 724 Gs Rs 3) = true := (join _ 121 8 129 rfl c3_42 (join _ 113 8 121 rfl c3_41 (join _ 105 8 113 rfl c3_40 (join _ 99 6 105 rfl c3_39 (join _ 93 6 99 rfl c3_38 (join _ 89 4 93 rfl c3_37 (join _ 85 4 89 rfl c3_36 (join _ 81 4 85 rfl c3_35 (join _ 77 4 81 rfl c3_34 (join _ 73 4 77 rfl c3_33 (join _ 69 4 73 rfl c3_32 (join _ 65 4 69 rfl c3_31 (join _ 61 4 65 rfl c3_30 (join _ 58 3 61 rfl c3_29 (join _ 55 3 58 rfl c3_28 (join _ 52 3 55 rfl c3_27 (join _ 49 3 52 rfl c3_26 (join _ 46 3 49 rfl c3_25 (join _ 43 3 46 rfl c3_24 (join _ 40 3 43 rfl c3_23 (join _ 37 3 40 rfl c3_22 (join _ 34 3 37 rfl c3_21 (join _ 31 3 34 rfl c3_20 (join _ 29 2 31 rfl c3_19 (join _ 27 2 29 rfl c3_18 (join _ 25 2 27 rfl c3_17 (join _ 23 2 25 rfl c3_16 (join _ 21 2 23 rfl c3_15 (join _ 19 2 21 rfl c3_14 (join _ 17 2 19 rfl c3_13 (join _ 15 2 17 rfl c3_12 (join _ 13 2 15 rfl c3_11 (join _ 11 2 13 rfl c3_10 (join _ 9 2 11 rfl c3_9 (join _ 8 1 9 rfl c3_8 (join _ 7 1 8 rfl c3_7 (join _ 6 1 7 rfl c3_6 (join _ 5 1 6 rfl c3_5 (join _ 4 1 5 rfl c3_4 (join _ 3 1 4 rfl c3_3 (join _ 2 1 3 rfl c3_2 (join _ 1 1 2 rfl c3_1 (join _ 0 1 1 rfl c3_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c2_42 : allR 121 8 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_41 : allR 113 8 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_40 : allR 105 8 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_39 : allR 99 6 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_38 : allR 93 6 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_37 : allR 89 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_36 : allR 85 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_35 : allR 81 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_34 : allR 77 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_33 : allR 73 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_32 : allR 69 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_31 : allR 65 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_30 : allR 61 4 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_29 : allR 58 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_28 : allR 55 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_27 : allR 52 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_26 : allR 49 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_25 : allR 46 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_24 : allR 43 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_23 : allR 40 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_22 : allR 37 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_21 : allR 34 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_20 : allR 31 3 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_19 : allR 29 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_18 : allR 27 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_17 : allR 25 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_16 : allR 23 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_15 : allR 21 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_14 : allR 19 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_13 : allR 17 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_12 : allR 15 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_11 : allR 13 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_10 : allR 11 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_9 : allR 9 2 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_8 : allR 8 1 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_7 : allR 7 1 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_6 : allR 6 1 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_5 : allR 5 1 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_4 : allR 4 1 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_3 : allR 3 1 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_2 : allR 2 1 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_1 : allR 1 1 (fR 128 724 Gs Rs 2) = true := by decide +kernel
private theorem c2_0 : allR 0 1 (fR 128 724 Gs Rs 2) = true := by decide +kernel
theorem c2 : all 129 (fR 128 724 Gs Rs 2) = true := (join _ 121 8 129 rfl c2_42 (join _ 113 8 121 rfl c2_41 (join _ 105 8 113 rfl c2_40 (join _ 99 6 105 rfl c2_39 (join _ 93 6 99 rfl c2_38 (join _ 89 4 93 rfl c2_37 (join _ 85 4 89 rfl c2_36 (join _ 81 4 85 rfl c2_35 (join _ 77 4 81 rfl c2_34 (join _ 73 4 77 rfl c2_33 (join _ 69 4 73 rfl c2_32 (join _ 65 4 69 rfl c2_31 (join _ 61 4 65 rfl c2_30 (join _ 58 3 61 rfl c2_29 (join _ 55 3 58 rfl c2_28 (join _ 52 3 55 rfl c2_27 (join _ 49 3 52 rfl c2_26 (join _ 46 3 49 rfl c2_25 (join _ 43 3 46 rfl c2_24 (join _ 40 3 43 rfl c2_23 (join _ 37 3 40 rfl c2_22 (join _ 34 3 37 rfl c2_21 (join _ 31 3 34 rfl c2_20 (join _ 29 2 31 rfl c2_19 (join _ 27 2 29 rfl c2_18 (join _ 25 2 27 rfl c2_17 (join _ 23 2 25 rfl c2_16 (join _ 21 2 23 rfl c2_15 (join _ 19 2 21 rfl c2_14 (join _ 17 2 19 rfl c2_13 (join _ 15 2 17 rfl c2_12 (join _ 13 2 15 rfl c2_11 (join _ 11 2 13 rfl c2_10 (join _ 9 2 11 rfl c2_9 (join _ 8 1 9 rfl c2_8 (join _ 7 1 8 rfl c2_7 (join _ 6 1 7 rfl c2_6 (join _ 5 1 6 rfl c2_5 (join _ 4 1 5 rfl c2_4 (join _ 3 1 4 rfl c2_3 (join _ 2 1 3 rfl c2_2 (join _ 1 1 2 rfl c2_1 (join _ 0 1 1 rfl c2_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem c1_42 : allR 121 8 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_41 : allR 113 8 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_40 : allR 105 8 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_39 : allR 99 6 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_38 : allR 93 6 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_37 : allR 89 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_36 : allR 85 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_35 : allR 81 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_34 : allR 77 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_33 : allR 73 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_32 : allR 69 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_31 : allR 65 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_30 : allR 61 4 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_29 : allR 58 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_28 : allR 55 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_27 : allR 52 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_26 : allR 49 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_25 : allR 46 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_24 : allR 43 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_23 : allR 40 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_22 : allR 37 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_21 : allR 34 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_20 : allR 31 3 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_19 : allR 29 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_18 : allR 27 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_17 : allR 25 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_16 : allR 23 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_15 : allR 21 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_14 : allR 19 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_13 : allR 17 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_12 : allR 15 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_11 : allR 13 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_10 : allR 11 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_9 : allR 9 2 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_8 : allR 8 1 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_7 : allR 7 1 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_6 : allR 6 1 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_5 : allR 5 1 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_4 : allR 4 1 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_3 : allR 3 1 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_2 : allR 2 1 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_1 : allR 1 1 (fR 128 724 Gs Rs 1) = true := by decide +kernel
private theorem c1_0 : allR 0 1 (fR 128 724 Gs Rs 1) = true := by decide +kernel
theorem c1 : all 129 (fR 128 724 Gs Rs 1) = true := (join _ 121 8 129 rfl c1_42 (join _ 113 8 121 rfl c1_41 (join _ 105 8 113 rfl c1_40 (join _ 99 6 105 rfl c1_39 (join _ 93 6 99 rfl c1_38 (join _ 89 4 93 rfl c1_37 (join _ 85 4 89 rfl c1_36 (join _ 81 4 85 rfl c1_35 (join _ 77 4 81 rfl c1_34 (join _ 73 4 77 rfl c1_33 (join _ 69 4 73 rfl c1_32 (join _ 65 4 69 rfl c1_31 (join _ 61 4 65 rfl c1_30 (join _ 58 3 61 rfl c1_29 (join _ 55 3 58 rfl c1_28 (join _ 52 3 55 rfl c1_27 (join _ 49 3 52 rfl c1_26 (join _ 46 3 49 rfl c1_25 (join _ 43 3 46 rfl c1_24 (join _ 40 3 43 rfl c1_23 (join _ 37 3 40 rfl c1_22 (join _ 34 3 37 rfl c1_21 (join _ 31 3 34 rfl c1_20 (join _ 29 2 31 rfl c1_19 (join _ 27 2 29 rfl c1_18 (join _ 25 2 27 rfl c1_17 (join _ 23 2 25 rfl c1_16 (join _ 21 2 23 rfl c1_15 (join _ 19 2 21 rfl c1_14 (join _ 17 2 19 rfl c1_13 (join _ 15 2 17 rfl c1_12 (join _ 13 2 15 rfl c1_11 (join _ 11 2 13 rfl c1_10 (join _ 9 2 11 rfl c1_9 (join _ 8 1 9 rfl c1_8 (join _ 7 1 8 rfl c1_7 (join _ 6 1 7 rfl c1_6 (join _ 5 1 6 rfl c1_5 (join _ 4 1 5 rfl c1_4 (join _ 3 1 4 rfl c1_3 (join _ 2 1 3 rfl c1_2 (join _ 1 1 2 rfl c1_1 (join _ 0 1 1 rfl c1_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
private theorem z_42 : allR 121 8 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_41 : allR 113 8 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_40 : allR 105 8 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_39 : allR 99 6 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_38 : allR 93 6 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_37 : allR 89 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_36 : allR 85 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_35 : allR 81 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_34 : allR 77 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_33 : allR 73 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_32 : allR 69 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_31 : allR 65 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_30 : allR 61 4 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_29 : allR 58 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_28 : allR 55 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_27 : allR 52 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_26 : allR 49 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_25 : allR 46 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_24 : allR 43 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_23 : allR 40 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_22 : allR 37 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_21 : allR 34 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_20 : allR 31 3 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_19 : allR 29 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_18 : allR 27 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_17 : allR 25 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_16 : allR 23 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_15 : allR 21 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_14 : allR 19 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_13 : allR 17 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_12 : allR 15 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_11 : allR 13 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_10 : allR 11 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_9 : allR 9 2 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_8 : allR 8 1 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_7 : allR 7 1 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_6 : allR 6 1 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_5 : allR 5 1 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_4 : allR 4 1 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_3 : allR 3 1 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_2 : allR 2 1 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_1 : allR 1 1 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
private theorem z_0 : allR 0 1 (fZ 128 724 Gs Rs Cs) = true := by decide +kernel
theorem z : all 129 (fZ 128 724 Gs Rs Cs) = true := (join _ 121 8 129 rfl z_42 (join _ 113 8 121 rfl z_41 (join _ 105 8 113 rfl z_40 (join _ 99 6 105 rfl z_39 (join _ 93 6 99 rfl z_38 (join _ 89 4 93 rfl z_37 (join _ 85 4 89 rfl z_36 (join _ 81 4 85 rfl z_35 (join _ 77 4 81 rfl z_34 (join _ 73 4 77 rfl z_33 (join _ 69 4 73 rfl z_32 (join _ 65 4 69 rfl z_31 (join _ 61 4 65 rfl z_30 (join _ 58 3 61 rfl z_29 (join _ 55 3 58 rfl z_28 (join _ 52 3 55 rfl z_27 (join _ 49 3 52 rfl z_26 (join _ 46 3 49 rfl z_25 (join _ 43 3 46 rfl z_24 (join _ 40 3 43 rfl z_23 (join _ 37 3 40 rfl z_22 (join _ 34 3 37 rfl z_21 (join _ 31 3 34 rfl z_20 (join _ 29 2 31 rfl z_19 (join _ 27 2 29 rfl z_18 (join _ 25 2 27 rfl z_17 (join _ 23 2 25 rfl z_16 (join _ 21 2 23 rfl z_15 (join _ 19 2 21 rfl z_14 (join _ 17 2 19 rfl z_13 (join _ 15 2 17 rfl z_12 (join _ 13 2 15 rfl z_11 (join _ 11 2 13 rfl z_10 (join _ 9 2 11 rfl z_9 (join _ 8 1 9 rfl z_8 (join _ 7 1 8 rfl z_7 (join _ 6 1 7 rfl z_6 (join _ 5 1 6 rfl z_5 (join _ 4 1 5 rfl z_4 (join _ 3 1 4 rfl z_3 (join _ 2 1 3 rfl z_2 (join _ 1 1 2 rfl z_1 (join _ 0 1 1 rfl z_0 (all_eq.mpr fun i hi => absurd hi (Nat.not_lt_zero i)))))))))))))))))))))))))))))))))))))))))))))
end Q128
namespace Q128
theorem o0 : okZ 128 (Sheet.at2 Sheet.Mf 0 2) 28 (gr Cs 0) = true := by decide +kernel
theorem o1 : okZ 128 (Sheet.at2 Sheet.Mf 1 2) 30 (gr Cs 1) = true := by decide +kernel
theorem o2 : okZ 128 (Sheet.at2 Sheet.Mf 2 2) 30 (gr Cs 2) = true := by decide +kernel
theorem ok : MeanLe 16 128 (Sheet.at2 Sheet.Mf 0 2 / 2 ^ 200) ∧ MeanLe 32 128 (Sheet.at2 Sheet.Mf 1 2 / 2 ^ 200) ∧ MeanLe 64 128 (Sheet.at2 Sheet.Mf 2 2 / 2 ^ 200) :=
  load_ok (by norm_num) mG mR s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) (ck0_ok z o0 o1 o2)
end Q128
end ShrincsGolfCandidate.CodeW.Mean
