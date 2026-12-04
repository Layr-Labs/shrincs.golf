import ShrincsGolfCandidate.Wct5.WctTripleRecurrence

/-! Kernel-checked inclusion–exclusion counts for even first digits. -/

namespace ShrincsGolfCandidate.Wct5.WctTriples
open ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook
set_option maxRecDepth 20000
set_option maxHeartbeats 900000

theorem eval_E0 : EVal 0 = 37544896359125 := rfl

theorem eval_E1 : EVal 1 = 11505640846148 := rfl

theorem eval_E2 : EVal 2 = 2384733186248 := rfl

theorem count3_2 : slice 3 [2] = 8185590275 := rfl

theorem count3_4 : slice 3 [4] = 20005087832 := rfl

theorem count3_6 : slice 3 [6] = 25666438018 := rfl

theorem count3_8 : slice 3 [8] = 24172564024 := rfl

theorem count3_10 : slice 3 [10] = 18466603921 := rfl

theorem count3_12 : slice 3 [12] = 11855518128 := rfl

theorem count3_14 : slice 3 [14] = 6450939532 := rfl

theorem count3_16 : slice 3 [16] = 2939591616 := rfl

theorem count3_18 : slice 3 [18] = 1085607627 := rfl

private theorem count4_2_1 : slice 4 [2, 1] = 2266202 := rfl

private theorem count4_2_2 : slice 4 [2, 2] = 7556224 := rfl

private theorem count4_2_3 : slice 4 [2, 3] = 13925399 := rfl

private theorem count4_2_4 : slice 4 [2, 4] = 19916807 := rfl

private theorem count4_2_5 : slice 4 [2, 5] = 24590237 := rfl

private theorem count4_2_6 : slice 4 [2, 6] = 27489041 := rfl

private theorem count4_2_7 : slice 4 [2, 7] = 28542788 := rfl

private theorem count4_2_8 : slice 4 [2, 8] = 27903450 := rfl

private theorem count4_2_9 : slice 4 [2, 9] = 25830774 := rfl

private theorem count4_2_10 : slice 4 [2, 10] = 22672734 := rfl

private theorem count4_2_11 : slice 4 [2, 11] = 18894845 := rfl

private theorem count4_2_12 : slice 4 [2, 12] = 14984915 := rfl

private theorem count4_2_13 : slice 4 [2, 13] = 11313644 := rfl

private theorem count4_2_14 : slice 4 [2, 14] = 8122656 := rfl

private theorem count4_2_15 : slice 4 [2, 15] = 5532009 := rfl

private theorem count4_2_16 : slice 4 [2, 16] = 3560535 := rfl

private theorem count4_2_17 : slice 4 [2, 17] = 2153250 := rfl

private theorem count4_2_18 : slice 4 [2, 18] = 1210962 := rfl

private theorem count4_2_19 : slice 4 [2, 19] = 622638 := rfl

theorem count4_2 : slice 4 [2] = 267089110 := by
  have h : slice 4 [2] = slice 4 [2, 1] + (slice 4 [2, 2] + (slice 4 [2, 3] + (slice 4 [2, 4] + (slice 4 [2, 5] + (slice 4 [2, 6] + (slice 4 [2, 7] + (slice 4 [2, 8] + (slice 4 [2, 9] + (slice 4 [2, 10] + (slice 4 [2, 11] + (slice 4 [2, 12] + (slice 4 [2, 13] + (slice 4 [2, 14] + (slice 4 [2, 15] + (slice 4 [2, 16] + (slice 4 [2, 17] + (slice 4 [2, 18] + (slice 4 [2, 19] + (0))))))))))))))))))) := rfl
  rw [h, count4_2_1, count4_2_2, count4_2_3, count4_2_4, count4_2_5, count4_2_6, count4_2_7, count4_2_8, count4_2_9, count4_2_10, count4_2_11, count4_2_12, count4_2_13, count4_2_14, count4_2_15, count4_2_16, count4_2_17, count4_2_18, count4_2_19]

private theorem count4_4_1 : slice 4 [4, 1] = 6178651 := rfl

private theorem count4_4_2 : slice 4 [4, 2] = 19916807 := rfl

private theorem count4_4_3 : slice 4 [4, 3] = 35489100 := rfl

private theorem count4_4_4 : slice 4 [4, 4] = 49124474 := rfl

private theorem count4_4_5 : slice 4 [4, 5] = 58786681 := rfl

private theorem count4_4_6 : slice 4 [4, 6] = 63694569 := rfl

private theorem count4_4_7 : slice 4 [4, 7] = 63857930 := rfl

private theorem count4_4_8 : slice 4 [4, 8] = 59858340 := rfl

private theorem count4_4_9 : slice 4 [4, 9] = 52757147 := rfl

private theorem count4_4_10 : slice 4 [4, 10] = 43842585 := rfl

private theorem count4_4_11 : slice 4 [4, 11] = 34393222 := rfl

private theorem count4_4_12 : slice 4 [4, 12] = 25484906 := rfl

private theorem count4_4_13 : slice 4 [4, 13] = 17809749 := rfl

private theorem count4_4_14 : slice 4 [4, 14] = 11697095 := rfl

private theorem count4_4_15 : slice 4 [4, 15] = 7178960 := rfl

private theorem count4_4_16 : slice 4 [4, 16] = 4078728 := rfl

private theorem count4_4_17 : slice 4 [4, 17] = 2113848 := rfl

private theorem count4_4_18 : slice 4 [4, 18] = 976312 := rfl

private theorem count4_4_19 : slice 4 [4, 19] = 386764 := rfl

theorem count4_4 : slice 4 [4] = 557625868 := by
  have h : slice 4 [4] = slice 4 [4, 1] + (slice 4 [4, 2] + (slice 4 [4, 3] + (slice 4 [4, 4] + (slice 4 [4, 5] + (slice 4 [4, 6] + (slice 4 [4, 7] + (slice 4 [4, 8] + (slice 4 [4, 9] + (slice 4 [4, 10] + (slice 4 [4, 11] + (slice 4 [4, 12] + (slice 4 [4, 13] + (slice 4 [4, 14] + (slice 4 [4, 15] + (slice 4 [4, 16] + (slice 4 [4, 17] + (slice 4 [4, 18] + (slice 4 [4, 19] + (0))))))))))))))))))) := rfl
  rw [h, count4_4_1, count4_4_2, count4_4_3, count4_4_4, count4_4_5, count4_4_6, count4_4_7, count4_4_8, count4_4_9, count4_4_10, count4_4_11, count4_4_12, count4_4_13, count4_4_14, count4_4_15, count4_4_16, count4_4_17, count4_4_18, count4_4_19]

private theorem count4_6_1 : slice 4 [6, 1] = 8813293 := rfl

private theorem count4_6_2 : slice 4 [6, 2] = 27489041 := rfl

private theorem count4_6_3 : slice 4 [6, 3] = 47471481 := rfl

private theorem count4_6_4 : slice 4 [6, 4] = 63694569 := rfl

private theorem count4_6_5 : slice 4 [6, 5] = 73624170 := rfl

private theorem count4_6_6 : slice 4 [6, 6] = 76550034 := rfl

private theorem count4_6_7 : slice 4 [6, 7] = 73153272 := rfl

private theorem count4_6_8 : slice 4 [6, 8] = 64972536 := rfl

private theorem count4_6_9 : slice 4 [6, 9] = 53920545 := rfl

private theorem count4_6_10 : slice 4 [6, 10] = 41884585 := rfl

private theorem count4_6_11 : slice 4 [6, 11] = 30433931 := rfl

private theorem count4_6_12 : slice 4 [6, 12] = 20645415 := rfl

private theorem count4_6_13 : slice 4 [6, 13] = 13009709 := rfl

private theorem count4_6_14 : slice 4 [6, 14] = 7546081 := rfl

private theorem count4_6_15 : slice 4 [6, 15] = 3970740 := rfl

private theorem count4_6_16 : slice 4 [6, 16] = 1853118 := rfl

private theorem count4_6_17 : slice 4 [6, 17] = 739827 := rfl

private theorem count4_6_18 : slice 4 [6, 18] = 237483 := rfl

private theorem count4_6_19 : slice 4 [6, 19] = 54297 := rfl

theorem count4_6 : slice 4 [6] = 610064127 := by
  have h : slice 4 [6] = slice 4 [6, 1] + (slice 4 [6, 2] + (slice 4 [6, 3] + (slice 4 [6, 4] + (slice 4 [6, 5] + (slice 4 [6, 6] + (slice 4 [6, 7] + (slice 4 [6, 8] + (slice 4 [6, 9] + (slice 4 [6, 10] + (slice 4 [6, 11] + (slice 4 [6, 12] + (slice 4 [6, 13] + (slice 4 [6, 14] + (slice 4 [6, 15] + (slice 4 [6, 16] + (slice 4 [6, 17] + (slice 4 [6, 18] + (slice 4 [6, 19] + (0))))))))))))))))))) := rfl
  rw [h, count4_6_1, count4_6_2, count4_6_3, count4_6_4, count4_6_5, count4_6_6, count4_6_7, count4_6_8, count4_6_9, count4_6_10, count4_6_11, count4_6_12, count4_6_13, count4_6_14, count4_6_15, count4_6_16, count4_6_17, count4_6_18, count4_6_19]

private theorem count4_8_1 : slice 4 [8, 1] = 9235950 := rfl

private theorem count4_8_2 : slice 4 [8, 2] = 27903450 := rfl

private theorem count4_8_3 : slice 4 [8, 3] = 46513804 := rfl

private theorem count4_8_4 : slice 4 [8, 4] = 59858340 := rfl

private theorem count4_8_5 : slice 4 [8, 5] = 65940830 := rfl

private theorem count4_8_6 : slice 4 [8, 6] = 64972536 := rfl

private theorem count4_8_7 : slice 4 [8, 7] = 58481118 := rfl

private theorem count4_8_8 : slice 4 [8, 8] = 48571072 := rfl

private theorem count4_8_9 : slice 4 [8, 9] = 37358948 := rfl

private theorem count4_8_10 : slice 4 [8, 10] = 26591808 := rfl

private theorem count4_8_11 : slice 4 [8, 11] = 17442890 := rfl

private theorem count4_8_12 : slice 4 [8, 12] = 10464914 := rfl

private theorem count4_8_13 : slice 4 [8, 13] = 5664297 := rfl

private theorem count4_8_14 : slice 4 [8, 14] = 2704775 := rfl

private theorem count4_8_15 : slice 4 [8, 15] = 1098740 := rfl

private theorem count4_8_16 : slice 4 [8, 16] = 356784 := rfl

private theorem count4_8_17 : slice 4 [8, 17] = 82192 := rfl

private theorem count4_8_18 : slice 4 [8, 18] = 10000 := rfl

private theorem count4_8_19 : slice 4 [8, 19] = 0 := rfl

theorem count4_8 : slice 4 [8] = 483252448 := by
  have h : slice 4 [8] = slice 4 [8, 1] + (slice 4 [8, 2] + (slice 4 [8, 3] + (slice 4 [8, 4] + (slice 4 [8, 5] + (slice 4 [8, 6] + (slice 4 [8, 7] + (slice 4 [8, 8] + (slice 4 [8, 9] + (slice 4 [8, 10] + (slice 4 [8, 11] + (slice 4 [8, 12] + (slice 4 [8, 13] + (slice 4 [8, 14] + (slice 4 [8, 15] + (slice 4 [8, 16] + (slice 4 [8, 17] + (slice 4 [8, 18] + (slice 4 [8, 19] + (0))))))))))))))))))) := rfl
  rw [h, count4_8_1, count4_8_2, count4_8_3, count4_8_4, count4_8_5, count4_8_6, count4_8_7, count4_8_8, count4_8_9, count4_8_10, count4_8_11, count4_8_12, count4_8_13, count4_8_14, count4_8_15, count4_8_16, count4_8_17, count4_8_18, count4_8_19]

private theorem count4_10_1 : slice 4 [10, 1] = 7838610 := rfl

private theorem count4_10_2 : slice 4 [10, 2] = 22672734 := rfl

private theorem count4_10_3 : slice 4 [10, 3] = 35975011 := rfl

private theorem count4_10_4 : slice 4 [10, 4] = 43842585 := rfl

private theorem count4_10_5 : slice 4 [10, 5] = 45471377 := rfl

private theorem count4_10_6 : slice 4 [10, 6] = 41884585 := rfl

private theorem count4_10_7 : slice 4 [10, 7] = 34936130 := rfl

private theorem count4_10_8 : slice 4 [10, 8] = 26591808 := rfl

private theorem count4_10_9 : slice 4 [10, 9] = 18473906 := rfl

private theorem count4_10_10 : slice 4 [10, 10] = 11639662 := rfl

private theorem count4_10_11 : slice 4 [10, 11] = 6565572 := rfl

private theorem count4_10_12 : slice 4 [10, 12] = 3248300 := rfl

private theorem count4_10_13 : slice 4 [10, 13] = 1360846 := rfl

private theorem count4_10_14 : slice 4 [10, 14] = 453894 := rfl

private theorem count4_10_15 : slice 4 [10, 15] = 106947 := rfl

private theorem count4_10_16 : slice 4 [10, 16] = 13225 := rfl

private theorem count4_10_17 : slice 4 [10, 17] = 0 := rfl

private theorem count4_10_18 : slice 4 [10, 18] = 0 := rfl

theorem count4_10 : slice 4 [10] = 301075192 := by
  have h : slice 4 [10] = slice 4 [10, 1] + (slice 4 [10, 2] + (slice 4 [10, 3] + (slice 4 [10, 4] + (slice 4 [10, 5] + (slice 4 [10, 6] + (slice 4 [10, 7] + (slice 4 [10, 8] + (slice 4 [10, 9] + (slice 4 [10, 10] + (slice 4 [10, 11] + (slice 4 [10, 12] + (slice 4 [10, 13] + (slice 4 [10, 14] + (slice 4 [10, 15] + (slice 4 [10, 16] + (slice 4 [10, 17] + (slice 4 [10, 18] + (0)))))))))))))))))) := rfl
  rw [h, count4_10_1, count4_10_2, count4_10_3, count4_10_4, count4_10_5, count4_10_6, count4_10_7, count4_10_8, count4_10_9, count4_10_10, count4_10_11, count4_10_12, count4_10_13, count4_10_14, count4_10_15, count4_10_16, count4_10_17, count4_10_18]

private theorem count4_12_1 : slice 4 [12, 1] = 5471089 := rfl

private theorem count4_12_2 : slice 4 [12, 2] = 14984915 := rfl

private theorem count4_12_3 : slice 4 [12, 3] = 22379790 := rfl

private theorem count4_12_4 : slice 4 [12, 4] = 25484906 := rfl

private theorem count4_12_5 : slice 4 [12, 5] = 24476923 := rfl

private theorem count4_12_6 : slice 4 [12, 6] = 20645415 := rfl

private theorem count4_12_7 : slice 4 [12, 7] = 15541276 := rfl

private theorem count4_12_8 : slice 4 [12, 8] = 10464914 := rfl

private theorem count4_12_9 : slice 4 [12, 9] = 6251112 := rfl

private theorem count4_12_10 : slice 4 [12, 10] = 3248300 := rfl

private theorem count4_12_11 : slice 4 [12, 11] = 1417990 := rfl

private theorem count4_12_12 : slice 4 [12, 12] = 489918 := rfl

private theorem count4_12_13 : slice 4 [12, 13] = 119043 := rfl

private theorem count4_12_14 : slice 4 [12, 14] = 15129 := rfl

private theorem count4_12_15 : slice 4 [12, 15] = 0 := rfl

private theorem count4_12_16 : slice 4 [12, 16] = 0 := rfl

theorem count4_12 : slice 4 [12] = 150990720 := by
  have h : slice 4 [12] = slice 4 [12, 1] + (slice 4 [12, 2] + (slice 4 [12, 3] + (slice 4 [12, 4] + (slice 4 [12, 5] + (slice 4 [12, 6] + (slice 4 [12, 7] + (slice 4 [12, 8] + (slice 4 [12, 9] + (slice 4 [12, 10] + (slice 4 [12, 11] + (slice 4 [12, 12] + (slice 4 [12, 13] + (slice 4 [12, 14] + (slice 4 [12, 15] + (slice 4 [12, 16] + (0)))))))))))))))) := rfl
  rw [h, count4_12_1, count4_12_2, count4_12_3, count4_12_4, count4_12_5, count4_12_6, count4_12_7, count4_12_8, count4_12_9, count4_12_10, count4_12_11, count4_12_12, count4_12_13, count4_12_14, count4_12_15, count4_12_16]

private theorem count4_14_1 : slice 4 [14, 1] = 3174838 := rfl

private theorem count4_14_2 : slice 4 [14, 2] = 8122656 := rfl

private theorem count4_14_3 : slice 4 [14, 3] = 11227309 := rfl

private theorem count4_14_4 : slice 4 [14, 4] = 11697095 := rfl

private theorem count4_14_5 : slice 4 [14, 5] = 10127469 := rfl

private theorem count4_14_6 : slice 4 [14, 6] = 7546081 := rfl

private theorem count4_14_7 : slice 4 [14, 7] = 4876519 := rfl

private theorem count4_14_8 : slice 4 [14, 8] = 2704775 := rfl

private theorem count4_14_9 : slice 4 [14, 9] = 1250086 := rfl

private theorem count4_14_10 : slice 4 [14, 10] = 453894 := rfl

private theorem count4_14_11 : slice 4 [14, 11] = 114939 := rfl

private theorem count4_14_12 : slice 4 [14, 12] = 15129 := rfl

private theorem count4_14_13 : slice 4 [14, 13] = 0 := rfl

private theorem count4_14_14 : slice 4 [14, 14] = 0 := rfl

theorem count4_14 : slice 4 [14] = 61310790 := by
  have h : slice 4 [14] = slice 4 [14, 1] + (slice 4 [14, 2] + (slice 4 [14, 3] + (slice 4 [14, 4] + (slice 4 [14, 5] + (slice 4 [14, 6] + (slice 4 [14, 7] + (slice 4 [14, 8] + (slice 4 [14, 9] + (slice 4 [14, 10] + (slice 4 [14, 11] + (slice 4 [14, 12] + (slice 4 [14, 13] + (slice 4 [14, 14] + (0)))))))))))))) := rfl
  rw [h, count4_14_1, count4_14_2, count4_14_3, count4_14_4, count4_14_5, count4_14_6, count4_14_7, count4_14_8, count4_14_9, count4_14_10, count4_14_11, count4_14_12, count4_14_13, count4_14_14]

private theorem count4_16_1 : slice 4 [16, 1] = 1521091 := rfl

private theorem count4_16_2 : slice 4 [16, 2] = 3560535 := rfl

private theorem count4_16_3 : slice 4 [16, 3] = 4435398 := rfl

private theorem count4_16_4 : slice 4 [16, 4] = 4078728 := rfl

private theorem count4_16_5 : slice 4 [16, 5] = 3026700 := rfl

private theorem count4_16_6 : slice 4 [16, 6] = 1853118 := rfl

private theorem count4_16_7 : slice 4 [16, 7] = 923650 := rfl

private theorem count4_16_8 : slice 4 [16, 8] = 356784 := rfl

private theorem count4_16_9 : slice 4 [16, 9] = 95499 := rfl

private theorem count4_16_10 : slice 4 [16, 10] = 13225 := rfl

private theorem count4_16_11 : slice 4 [16, 11] = 0 := rfl

private theorem count4_16_12 : slice 4 [16, 12] = 0 := rfl

theorem count4_16 : slice 4 [16] = 19864728 := by
  have h : slice 4 [16] = slice 4 [16, 1] + (slice 4 [16, 2] + (slice 4 [16, 3] + (slice 4 [16, 4] + (slice 4 [16, 5] + (slice 4 [16, 6] + (slice 4 [16, 7] + (slice 4 [16, 8] + (slice 4 [16, 9] + (slice 4 [16, 10] + (slice 4 [16, 11] + (slice 4 [16, 12] + (0)))))))))))) := rfl
  rw [h, count4_16_1, count4_16_2, count4_16_3, count4_16_4, count4_16_5, count4_16_6, count4_16_7, count4_16_8, count4_16_9, count4_16_10, count4_16_11, count4_16_12]

private theorem count4_18_1 : slice 4 [18, 1] = 585816 := rfl

private theorem count4_18_2 : slice 4 [18, 2] = 1210962 := rfl

private theorem count4_18_3 : slice 4 [18, 3] = 1292814 := rfl

private theorem count4_18_4 : slice 4 [18, 4] = 976312 := rfl

private theorem count4_18_5 : slice 4 [18, 5] = 558125 := rfl

private theorem count4_18_6 : slice 4 [18, 6] = 237483 := rfl

private theorem count4_18_7 : slice 4 [18, 7] = 68306 := rfl

private theorem count4_18_8 : slice 4 [18, 8] = 10000 := rfl

private theorem count4_18_9 : slice 4 [18, 9] = 0 := rfl

private theorem count4_18_10 : slice 4 [18, 10] = 0 := rfl

theorem count4_18 : slice 4 [18] = 4939818 := by
  have h : slice 4 [18] = slice 4 [18, 1] + (slice 4 [18, 2] + (slice 4 [18, 3] + (slice 4 [18, 4] + (slice 4 [18, 5] + (slice 4 [18, 6] + (slice 4 [18, 7] + (slice 4 [18, 8] + (slice 4 [18, 9] + (slice 4 [18, 10] + (0)))))))))) := rfl
  rw [h, count4_18_1, count4_18_2, count4_18_3, count4_18_4, count4_18_5, count4_18_6, count4_18_7, count4_18_8, count4_18_9, count4_18_10]

end ShrincsGolfCandidate.Wct5.WctTriples
