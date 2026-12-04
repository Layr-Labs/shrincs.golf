import ShrincsGolfCandidate.Wct5.WctTripleRecurrence

/-! Kernel-checked inclusion–exclusion counts for odd first digits. -/

namespace ShrincsGolfCandidate.Wct5.WctTriples
open ShrincsGolfCandidate.Wct5 ShrincsGolfCandidate.Wct5.Codebook
set_option maxRecDepth 20000
set_option maxHeartbeats 900000

theorem count3_1 : slice 3 [1] = 2554864652 := rfl

theorem count3_3 : slice 3 [3] = 14516802980 := rfl

theorem count3_5 : slice 3 [5] = 23815099232 := rfl

theorem count3_7 : slice 3 [7] = 25670173068 := rfl

theorem count3_9 : slice 3 [9] = 21621308772 := rfl

theorem count3_11 : slice 3 [11] = 15105609648 := rfl

theorem count3_13 : slice 3 [13] = 8930599120 := rfl

theorem count3_15 : slice 3 [15] = 4459023552 := rfl

theorem count3_17 : slice 3 [17] = 1839526364 := rfl

theorem count3_19 : slice 3 [19] = 598874380 := rfl

private theorem count4_1_1 : slice 4 [1, 1] = 668592 := rfl

private theorem count4_1_2 : slice 4 [1, 2] = 2266202 := rfl

private theorem count4_1_3 : slice 4 [1, 3] = 4247212 := rfl

private theorem count4_1_4 : slice 4 [1, 4] = 6178651 := rfl

private theorem count4_1_5 : slice 4 [1, 5] = 7757585 := rfl

private theorem count4_1_6 : slice 4 [1, 6] = 8813293 := rfl

private theorem count4_1_7 : slice 4 [1, 7] = 9293757 := rfl

private theorem count4_1_8 : slice 4 [1, 8] = 9235950 := rfl

private theorem count4_1_9 : slice 4 [1, 9] = 8719362 := rfl

private theorem count4_1_10 : slice 4 [1, 10] = 7838610 := rfl

private theorem count4_1_11 : slice 4 [1, 11] = 6704082 := rfl

private theorem count4_1_12 : slice 4 [1, 12] = 5471089 := rfl

private theorem count4_1_13 : slice 4 [1, 13] = 4264971 := rfl

private theorem count4_1_14 : slice 4 [1, 14] = 3174838 := rfl

private theorem count4_1_15 : slice 4 [1, 15] = 2253405 := rfl

private theorem count4_1_16 : slice 4 [1, 16] = 1521091 := rfl

private theorem count4_1_17 : slice 4 [1, 17] = 972774 := rfl

private theorem count4_1_18 : slice 4 [1, 18] = 585816 := rfl

private theorem count4_1_19 : slice 4 [1, 19] = 328194 := rfl

theorem count4_1 : slice 4 [1] = 90295474 := by
  have h : slice 4 [1] = slice 4 [1, 1] + (slice 4 [1, 2] + (slice 4 [1, 3] + (slice 4 [1, 4] + (slice 4 [1, 5] + (slice 4 [1, 6] + (slice 4 [1, 7] + (slice 4 [1, 8] + (slice 4 [1, 9] + (slice 4 [1, 10] + (slice 4 [1, 11] + (slice 4 [1, 12] + (slice 4 [1, 13] + (slice 4 [1, 14] + (slice 4 [1, 15] + (slice 4 [1, 16] + (slice 4 [1, 17] + (slice 4 [1, 18] + (slice 4 [1, 19] + (0))))))))))))))))))) := rfl
  rw [h, count4_1_1, count4_1_2, count4_1_3, count4_1_4, count4_1_5, count4_1_6, count4_1_7, count4_1_8, count4_1_9, count4_1_10, count4_1_11, count4_1_12, count4_1_13, count4_1_14, count4_1_15, count4_1_16, count4_1_17, count4_1_18, count4_1_19]

private theorem count4_3_1 : slice 4 [3, 1] = 4247212 := rfl

private theorem count4_3_2 : slice 4 [3, 2] = 13925399 := rfl

private theorem count4_3_3 : slice 4 [3, 3] = 25231587 := rfl

private theorem count4_3_4 : slice 4 [3, 4] = 35489100 := rfl

private theorem count4_3_5 : slice 4 [3, 5] = 43119474 := rfl

private theorem count4_3_6 : slice 4 [3, 6] = 47471481 := rfl

private theorem count4_3_7 : slice 4 [3, 7] = 48502097 := rfl

private theorem count4_3_8 : slice 4 [3, 8] = 46513804 := rfl

private theorem count4_3_9 : slice 4 [3, 9] = 42067656 := rfl

private theorem count4_3_10 : slice 4 [3, 10] = 35975011 := rfl

private theorem count4_3_11 : slice 4 [3, 11] = 29134997 := rfl

private theorem count4_3_12 : slice 4 [3, 12] = 22379790 := rfl

private theorem count4_3_13 : slice 4 [3, 13] = 16297421 := rfl

private theorem count4_3_14 : slice 4 [3, 14] = 11227309 := rfl

private theorem count4_3_15 : slice 4 [3, 15] = 7289676 := rfl

private theorem count4_3_16 : slice 4 [3, 16] = 4435398 := rfl

private theorem count4_3_17 : slice 4 [3, 17] = 2504844 := rfl

private theorem count4_3_18 : slice 4 [3, 18] = 1292814 := rfl

private theorem count4_3_19 : slice 4 [3, 19] = 594864 := rfl

theorem count4_3 : slice 4 [3] = 437699934 := by
  have h : slice 4 [3] = slice 4 [3, 1] + (slice 4 [3, 2] + (slice 4 [3, 3] + (slice 4 [3, 4] + (slice 4 [3, 5] + (slice 4 [3, 6] + (slice 4 [3, 7] + (slice 4 [3, 8] + (slice 4 [3, 9] + (slice 4 [3, 10] + (slice 4 [3, 11] + (slice 4 [3, 12] + (slice 4 [3, 13] + (slice 4 [3, 14] + (slice 4 [3, 15] + (slice 4 [3, 16] + (slice 4 [3, 17] + (slice 4 [3, 18] + (slice 4 [3, 19] + (0))))))))))))))))))) := rfl
  rw [h, count4_3_1, count4_3_2, count4_3_3, count4_3_4, count4_3_5, count4_3_6, count4_3_7, count4_3_8, count4_3_9, count4_3_10, count4_3_11, count4_3_12, count4_3_13, count4_3_14, count4_3_15, count4_3_16, count4_3_17, count4_3_18, count4_3_19]

private theorem count4_5_1 : slice 4 [5, 1] = 7757585 := rfl

private theorem count4_5_2 : slice 4 [5, 2] = 24590237 := rfl

private theorem count4_5_3 : slice 4 [5, 3] = 43119474 := rfl

private theorem count4_5_4 : slice 4 [5, 4] = 58786681 := rfl

private theorem count4_5_5 : slice 4 [5, 5] = 69238688 := rfl

private theorem count4_5_6 : slice 4 [5, 6] = 73624170 := rfl

private theorem count4_5_7 : slice 4 [5, 7] = 72167997 := rfl

private theorem count4_5_8 : slice 4 [5, 8] = 65940830 := rfl

private theorem count4_5_9 : slice 4 [5, 9] = 56485129 := rfl

private theorem count4_5_10 : slice 4 [5, 10] = 45471377 := rfl

private theorem count4_5_11 : slice 4 [5, 11] = 34415160 := rfl

private theorem count4_5_12 : slice 4 [5, 12] = 24476923 := rfl

private theorem count4_5_13 : slice 4 [5, 13] = 16310816 := rfl

private theorem count4_5_14 : slice 4 [5, 14] = 10127469 := rfl

private theorem count4_5_15 : slice 4 [5, 15] = 5804617 := rfl

private theorem count4_5_16 : slice 4 [5, 16] = 3026700 := rfl

private theorem count4_5_17 : slice 4 [5, 17] = 1403650 := rfl

private theorem count4_5_18 : slice 4 [5, 18] = 558125 := rfl

private theorem count4_5_19 : slice 4 [5, 19] = 178500 := rfl

theorem count4_5 : slice 4 [5] = 613484128 := by
  have h : slice 4 [5] = slice 4 [5, 1] + (slice 4 [5, 2] + (slice 4 [5, 3] + (slice 4 [5, 4] + (slice 4 [5, 5] + (slice 4 [5, 6] + (slice 4 [5, 7] + (slice 4 [5, 8] + (slice 4 [5, 9] + (slice 4 [5, 10] + (slice 4 [5, 11] + (slice 4 [5, 12] + (slice 4 [5, 13] + (slice 4 [5, 14] + (slice 4 [5, 15] + (slice 4 [5, 16] + (slice 4 [5, 17] + (slice 4 [5, 18] + (slice 4 [5, 19] + (0))))))))))))))))))) := rfl
  rw [h, count4_5_1, count4_5_2, count4_5_3, count4_5_4, count4_5_5, count4_5_6, count4_5_7, count4_5_8, count4_5_9, count4_5_10, count4_5_11, count4_5_12, count4_5_13, count4_5_14, count4_5_15, count4_5_16, count4_5_17, count4_5_18, count4_5_19]

private theorem count4_7_1 : slice 4 [7, 1] = 9293757 := rfl

private theorem count4_7_2 : slice 4 [7, 2] = 28542788 := rfl

private theorem count4_7_3 : slice 4 [7, 3] = 48502097 := rfl

private theorem count4_7_4 : slice 4 [7, 4] = 63857930 := rfl

private theorem count4_7_5 : slice 4 [7, 5] = 72167997 := rfl

private theorem count4_7_6 : slice 4 [7, 6] = 73153272 := rfl

private theorem count4_7_7 : slice 4 [7, 7] = 67956921 := rfl

private theorem count4_7_8 : slice 4 [7, 8] = 58481118 := rfl

private theorem count4_7_9 : slice 4 [7, 9] = 46837705 := rfl

private theorem count4_7_10 : slice 4 [7, 10] = 34936130 := rfl

private theorem count4_7_11 : slice 4 [7, 11] = 24218873 := rfl

private theorem count4_7_12 : slice 4 [7, 12] = 15541276 := rfl

private theorem count4_7_13 : slice 4 [7, 13] = 9152602 := rfl

private theorem count4_7_14 : slice 4 [7, 14] = 4876519 := rfl

private theorem count4_7_15 : slice 4 [7, 15] = 2298007 := rfl

private theorem count4_7_16 : slice 4 [7, 16] = 923650 := rfl

private theorem count4_7_17 : slice 4 [7, 17] = 297675 := rfl

private theorem count4_7_18 : slice 4 [7, 18] = 68306 := rfl

private theorem count4_7_19 : slice 4 [7, 19] = 8281 := rfl

theorem count4_7 : slice 4 [7] = 561114904 := by
  have h : slice 4 [7] = slice 4 [7, 1] + (slice 4 [7, 2] + (slice 4 [7, 3] + (slice 4 [7, 4] + (slice 4 [7, 5] + (slice 4 [7, 6] + (slice 4 [7, 7] + (slice 4 [7, 8] + (slice 4 [7, 9] + (slice 4 [7, 10] + (slice 4 [7, 11] + (slice 4 [7, 12] + (slice 4 [7, 13] + (slice 4 [7, 14] + (slice 4 [7, 15] + (slice 4 [7, 16] + (slice 4 [7, 17] + (slice 4 [7, 18] + (slice 4 [7, 19] + (0))))))))))))))))))) := rfl
  rw [h, count4_7_1, count4_7_2, count4_7_3, count4_7_4, count4_7_5, count4_7_6, count4_7_7, count4_7_8, count4_7_9, count4_7_10, count4_7_11, count4_7_12, count4_7_13, count4_7_14, count4_7_15, count4_7_16, count4_7_17, count4_7_18, count4_7_19]

private theorem count4_9_1 : slice 4 [9, 1] = 8719362 := rfl

private theorem count4_9_2 : slice 4 [9, 2] = 25830774 := rfl

private theorem count4_9_3 : slice 4 [9, 3] = 42067656 := rfl

private theorem count4_9_4 : slice 4 [9, 4] = 52757147 := rfl

private theorem count4_9_5 : slice 4 [9, 5] = 56485129 := rfl

private theorem count4_9_6 : slice 4 [9, 6] = 53920545 := rfl

private theorem count4_9_7 : slice 4 [9, 7] = 46837705 := rfl

private theorem count4_9_8 : slice 4 [9, 8] = 37358948 := rfl

private theorem count4_9_9 : slice 4 [9, 9] = 27423660 := rfl

private theorem count4_9_10 : slice 4 [9, 10] = 18473906 := rfl

private theorem count4_9_11 : slice 4 [9, 11] = 11332486 := rfl

private theorem count4_9_12 : slice 4 [9, 12] = 6251112 := rfl

private theorem count4_9_13 : slice 4 [9, 13] = 3034172 := rfl

private theorem count4_9_14 : slice 4 [9, 14] = 1250086 := rfl

private theorem count4_9_15 : slice 4 [9, 15] = 410799 := rfl

private theorem count4_9_16 : slice 4 [9, 16] = 95499 := rfl

private theorem count4_9_17 : slice 4 [9, 17] = 11664 := rfl

private theorem count4_9_18 : slice 4 [9, 18] = 0 := rfl

private theorem count4_9_19 : slice 4 [9, 19] = 0 := rfl

theorem count4_9 : slice 4 [9] = 392260650 := by
  have h : slice 4 [9] = slice 4 [9, 1] + (slice 4 [9, 2] + (slice 4 [9, 3] + (slice 4 [9, 4] + (slice 4 [9, 5] + (slice 4 [9, 6] + (slice 4 [9, 7] + (slice 4 [9, 8] + (slice 4 [9, 9] + (slice 4 [9, 10] + (slice 4 [9, 11] + (slice 4 [9, 12] + (slice 4 [9, 13] + (slice 4 [9, 14] + (slice 4 [9, 15] + (slice 4 [9, 16] + (slice 4 [9, 17] + (slice 4 [9, 18] + (slice 4 [9, 19] + (0))))))))))))))))))) := rfl
  rw [h, count4_9_1, count4_9_2, count4_9_3, count4_9_4, count4_9_5, count4_9_6, count4_9_7, count4_9_8, count4_9_9, count4_9_10, count4_9_11, count4_9_12, count4_9_13, count4_9_14, count4_9_15, count4_9_16, count4_9_17, count4_9_18, count4_9_19]

private theorem count4_11_1 : slice 4 [11, 1] = 6704082 := rfl

private theorem count4_11_2 : slice 4 [11, 2] = 18894845 := rfl

private theorem count4_11_3 : slice 4 [11, 3] = 29134997 := rfl

private theorem count4_11_4 : slice 4 [11, 4] = 34393222 := rfl

private theorem count4_11_5 : slice 4 [11, 5] = 34415160 := rfl

private theorem count4_11_6 : slice 4 [11, 6] = 30433931 := rfl

private theorem count4_11_7 : slice 4 [11, 7] = 24218873 := rfl

private theorem count4_11_8 : slice 4 [11, 8] = 17442890 := rfl

private theorem count4_11_9 : slice 4 [11, 9] = 11332486 := rfl

private theorem count4_11_10 : slice 4 [11, 10] = 6565572 := rfl

private theorem count4_11_11 : slice 4 [11, 11] = 3321300 := rfl

private theorem count4_11_12 : slice 4 [11, 12] = 1417990 := rfl

private theorem count4_11_13 : slice 4 [11, 13] = 480783 := rfl

private theorem count4_11_14 : slice 4 [11, 14] = 114939 := rfl

private theorem count4_11_15 : slice 4 [11, 15] = 14400 := rfl

private theorem count4_11_16 : slice 4 [11, 16] = 0 := rfl

private theorem count4_11_17 : slice 4 [11, 17] = 0 := rfl

theorem count4_11 : slice 4 [11] = 218885470 := by
  have h : slice 4 [11] = slice 4 [11, 1] + (slice 4 [11, 2] + (slice 4 [11, 3] + (slice 4 [11, 4] + (slice 4 [11, 5] + (slice 4 [11, 6] + (slice 4 [11, 7] + (slice 4 [11, 8] + (slice 4 [11, 9] + (slice 4 [11, 10] + (slice 4 [11, 11] + (slice 4 [11, 12] + (slice 4 [11, 13] + (slice 4 [11, 14] + (slice 4 [11, 15] + (slice 4 [11, 16] + (slice 4 [11, 17] + (0))))))))))))))))) := rfl
  rw [h, count4_11_1, count4_11_2, count4_11_3, count4_11_4, count4_11_5, count4_11_6, count4_11_7, count4_11_8, count4_11_9, count4_11_10, count4_11_11, count4_11_12, count4_11_13, count4_11_14, count4_11_15, count4_11_16, count4_11_17]

private theorem count4_13_1 : slice 4 [13, 1] = 4264971 := rfl

private theorem count4_13_2 : slice 4 [13, 2] = 11313644 := rfl

private theorem count4_13_3 : slice 4 [13, 3] = 16297421 := rfl

private theorem count4_13_4 : slice 4 [13, 4] = 17809749 := rfl

private theorem count4_13_5 : slice 4 [13, 5] = 16310816 := rfl

private theorem count4_13_6 : slice 4 [13, 6] = 13009709 := rfl

private theorem count4_13_7 : slice 4 [13, 7] = 9152602 := rfl

private theorem count4_13_8 : slice 4 [13, 8] = 5664297 := rfl

private theorem count4_13_9 : slice 4 [13, 9] = 3034172 := rfl

private theorem count4_13_10 : slice 4 [13, 10] = 1360846 := rfl

private theorem count4_13_11 : slice 4 [13, 11] = 480783 := rfl

private theorem count4_13_12 : slice 4 [13, 12] = 119043 := rfl

private theorem count4_13_13 : slice 4 [13, 13] = 15376 := rfl

private theorem count4_13_14 : slice 4 [13, 14] = 0 := rfl

private theorem count4_13_15 : slice 4 [13, 15] = 0 := rfl

theorem count4_13 : slice 4 [13] = 98833429 := by
  have h : slice 4 [13] = slice 4 [13, 1] + (slice 4 [13, 2] + (slice 4 [13, 3] + (slice 4 [13, 4] + (slice 4 [13, 5] + (slice 4 [13, 6] + (slice 4 [13, 7] + (slice 4 [13, 8] + (slice 4 [13, 9] + (slice 4 [13, 10] + (slice 4 [13, 11] + (slice 4 [13, 12] + (slice 4 [13, 13] + (slice 4 [13, 14] + (slice 4 [13, 15] + (0))))))))))))))) := rfl
  rw [h, count4_13_1, count4_13_2, count4_13_3, count4_13_4, count4_13_5, count4_13_6, count4_13_7, count4_13_8, count4_13_9, count4_13_10, count4_13_11, count4_13_12, count4_13_13, count4_13_14, count4_13_15]

private theorem count4_15_1 : slice 4 [15, 1] = 2253405 := rfl

private theorem count4_15_2 : slice 4 [15, 2] = 5532009 := rfl

private theorem count4_15_3 : slice 4 [15, 3] = 7289676 := rfl

private theorem count4_15_4 : slice 4 [15, 4] = 7178960 := rfl

private theorem count4_15_5 : slice 4 [15, 5] = 5804617 := rfl

private theorem count4_15_6 : slice 4 [15, 6] = 3970740 := rfl

private theorem count4_15_7 : slice 4 [15, 7] = 2298007 := rfl

private theorem count4_15_8 : slice 4 [15, 8] = 1098740 := rfl

private theorem count4_15_9 : slice 4 [15, 9] = 410799 := rfl

private theorem count4_15_10 : slice 4 [15, 10] = 106947 := rfl

private theorem count4_15_11 : slice 4 [15, 11] = 14400 := rfl

private theorem count4_15_12 : slice 4 [15, 12] = 0 := rfl

private theorem count4_15_13 : slice 4 [15, 13] = 0 := rfl

theorem count4_15 : slice 4 [15] = 35958300 := by
  have h : slice 4 [15] = slice 4 [15, 1] + (slice 4 [15, 2] + (slice 4 [15, 3] + (slice 4 [15, 4] + (slice 4 [15, 5] + (slice 4 [15, 6] + (slice 4 [15, 7] + (slice 4 [15, 8] + (slice 4 [15, 9] + (slice 4 [15, 10] + (slice 4 [15, 11] + (slice 4 [15, 12] + (slice 4 [15, 13] + (0))))))))))))) := rfl
  rw [h, count4_15_1, count4_15_2, count4_15_3, count4_15_4, count4_15_5, count4_15_6, count4_15_7, count4_15_8, count4_15_9, count4_15_10, count4_15_11, count4_15_12, count4_15_13]

private theorem count4_17_1 : slice 4 [17, 1] = 972774 := rfl

private theorem count4_17_2 : slice 4 [17, 2] = 2153250 := rfl

private theorem count4_17_3 : slice 4 [17, 3] = 2504844 := rfl

private theorem count4_17_4 : slice 4 [17, 4] = 2113848 := rfl

private theorem count4_17_5 : slice 4 [17, 5] = 1403650 := rfl

private theorem count4_17_6 : slice 4 [17, 6] = 739827 := rfl

private theorem count4_17_7 : slice 4 [17, 7] = 297675 := rfl

private theorem count4_17_8 : slice 4 [17, 8] = 82192 := rfl

private theorem count4_17_9 : slice 4 [17, 9] = 11664 := rfl

private theorem count4_17_10 : slice 4 [17, 10] = 0 := rfl

private theorem count4_17_11 : slice 4 [17, 11] = 0 := rfl

theorem count4_17 : slice 4 [17] = 10279724 := by
  have h : slice 4 [17] = slice 4 [17, 1] + (slice 4 [17, 2] + (slice 4 [17, 3] + (slice 4 [17, 4] + (slice 4 [17, 5] + (slice 4 [17, 6] + (slice 4 [17, 7] + (slice 4 [17, 8] + (slice 4 [17, 9] + (slice 4 [17, 10] + (slice 4 [17, 11] + (0))))))))))) := rfl
  rw [h, count4_17_1, count4_17_2, count4_17_3, count4_17_4, count4_17_5, count4_17_6, count4_17_7, count4_17_8, count4_17_9, count4_17_10, count4_17_11]

private theorem count4_19_1 : slice 4 [19, 1] = 328194 := rfl

private theorem count4_19_2 : slice 4 [19, 2] = 622638 := rfl

private theorem count4_19_3 : slice 4 [19, 3] = 594864 := rfl

private theorem count4_19_4 : slice 4 [19, 4] = 386764 := rfl

private theorem count4_19_5 : slice 4 [19, 5] = 178500 := rfl

private theorem count4_19_6 : slice 4 [19, 6] = 54297 := rfl

private theorem count4_19_7 : slice 4 [19, 7] = 8281 := rfl

private theorem count4_19_8 : slice 4 [19, 8] = 0 := rfl

private theorem count4_19_9 : slice 4 [19, 9] = 0 := rfl

theorem count4_19 : slice 4 [19] = 2173538 := by
  have h : slice 4 [19] = slice 4 [19, 1] + (slice 4 [19, 2] + (slice 4 [19, 3] + (slice 4 [19, 4] + (slice 4 [19, 5] + (slice 4 [19, 6] + (slice 4 [19, 7] + (slice 4 [19, 8] + (slice 4 [19, 9] + (0))))))))) := rfl
  rw [h, count4_19_1, count4_19_2, count4_19_3, count4_19_4, count4_19_5, count4_19_6, count4_19_7, count4_19_8, count4_19_9]

end ShrincsGolfCandidate.Wct5.WctTriples
