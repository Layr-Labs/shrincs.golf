import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R060
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R060
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R060

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c60_0_8 : NatSpan (Cell row060 186960 1) 0 8 := by decide +kernel
private theorem c60_8_4 : NatSpan (Cell row060 186960 1) 8 4 := by decide +kernel
private theorem c60_12_5 : NatSpan (Cell row060 186960 1) 12 5 := by decide +kernel
private theorem c60_8_9 : NatSpan (Cell row060 186960 1) 8 9 := @natSpan_join (Cell row060 186960 1) 8 4 5 c60_8_4 c60_12_5
private theorem c60_0_17 : NatSpan (Cell row060 186960 1) 0 17 := @natSpan_join (Cell row060 186960 1) 0 8 9 c60_0_8 c60_8_9
private theorem c60_17_4 : NatSpan (Cell row060 186960 1) 17 4 := by decide +kernel
private theorem c60_21_5 : NatSpan (Cell row060 186960 1) 21 5 := by decide +kernel
private theorem c60_17_9 : NatSpan (Cell row060 186960 1) 17 9 := @natSpan_join (Cell row060 186960 1) 17 4 5 c60_17_4 c60_21_5
private theorem c60_26_4 : NatSpan (Cell row060 186960 1) 26 4 := by decide +kernel
private theorem c60_30_5 : NatSpan (Cell row060 186960 1) 30 5 := by decide +kernel
private theorem c60_26_9 : NatSpan (Cell row060 186960 1) 26 9 := @natSpan_join (Cell row060 186960 1) 26 4 5 c60_26_4 c60_30_5
private theorem c60_17_18 : NatSpan (Cell row060 186960 1) 17 18 := @natSpan_join (Cell row060 186960 1) 17 9 9 c60_17_9 c60_26_9
private theorem c60_0_35 : NatSpan (Cell row060 186960 1) 0 35 := @natSpan_join (Cell row060 186960 1) 0 17 18 c60_0_17 c60_17_18
private theorem c60_35_4 : NatSpan (Cell row060 186960 1) 35 4 := by decide +kernel
private theorem c60_39_5 : NatSpan (Cell row060 186960 1) 39 5 := by decide +kernel
private theorem c60_35_9 : NatSpan (Cell row060 186960 1) 35 9 := @natSpan_join (Cell row060 186960 1) 35 4 5 c60_35_4 c60_39_5
private theorem c60_44_4 : NatSpan (Cell row060 186960 1) 44 4 := by decide +kernel
private theorem c60_48_5 : NatSpan (Cell row060 186960 1) 48 5 := by decide +kernel
private theorem c60_44_9 : NatSpan (Cell row060 186960 1) 44 9 := @natSpan_join (Cell row060 186960 1) 44 4 5 c60_44_4 c60_48_5
private theorem c60_35_18 : NatSpan (Cell row060 186960 1) 35 18 := @natSpan_join (Cell row060 186960 1) 35 9 9 c60_35_9 c60_44_9
private theorem c60_53_4 : NatSpan (Cell row060 186960 1) 53 4 := by decide +kernel
private theorem c60_57_5 : NatSpan (Cell row060 186960 1) 57 5 := by decide +kernel
private theorem c60_53_9 : NatSpan (Cell row060 186960 1) 53 9 := @natSpan_join (Cell row060 186960 1) 53 4 5 c60_53_4 c60_57_5
private theorem c60_62_4 : NatSpan (Cell row060 186960 1) 62 4 := by decide +kernel
private theorem c60_66_5 : NatSpan (Cell row060 186960 1) 66 5 := by decide +kernel
private theorem c60_62_9 : NatSpan (Cell row060 186960 1) 62 9 := @natSpan_join (Cell row060 186960 1) 62 4 5 c60_62_4 c60_66_5
private theorem c60_53_18 : NatSpan (Cell row060 186960 1) 53 18 := @natSpan_join (Cell row060 186960 1) 53 9 9 c60_53_9 c60_62_9
private theorem c60_35_36 : NatSpan (Cell row060 186960 1) 35 36 := @natSpan_join (Cell row060 186960 1) 35 18 18 c60_35_18 c60_53_18
private theorem c60_0_71 : NatSpan (Cell row060 186960 1) 0 71 := @natSpan_join (Cell row060 186960 1) 0 35 36 c60_0_35 c60_35_36
theorem romRow060 : ∀ j : Fin 71, Cell row060 186960 1 j.val := natSpan_zero c60_0_71
private theorem c61_0_5 : NatSpan (Cell row061 187244 1) 0 5 := by decide +kernel
private theorem c61_5_6 : NatSpan (Cell row061 187244 1) 5 6 := by decide +kernel
private theorem c61_0_11 : NatSpan (Cell row061 187244 1) 0 11 := @natSpan_join (Cell row061 187244 1) 0 5 6 c61_0_5 c61_5_6
private theorem c61_11_5 : NatSpan (Cell row061 187244 1) 11 5 := by decide +kernel
private theorem c61_16_6 : NatSpan (Cell row061 187244 1) 16 6 := by decide +kernel
private theorem c61_11_11 : NatSpan (Cell row061 187244 1) 11 11 := @natSpan_join (Cell row061 187244 1) 11 5 6 c61_11_5 c61_16_6
private theorem c61_0_22 : NatSpan (Cell row061 187244 1) 0 22 := @natSpan_join (Cell row061 187244 1) 0 11 11 c61_0_11 c61_11_11
private theorem c61_22_5 : NatSpan (Cell row061 187244 1) 22 5 := by decide +kernel
private theorem c61_27_6 : NatSpan (Cell row061 187244 1) 27 6 := by decide +kernel
private theorem c61_22_11 : NatSpan (Cell row061 187244 1) 22 11 := @natSpan_join (Cell row061 187244 1) 22 5 6 c61_22_5 c61_27_6
private theorem c61_33_5 : NatSpan (Cell row061 187244 1) 33 5 := by decide +kernel
private theorem c61_38_6 : NatSpan (Cell row061 187244 1) 38 6 := by decide +kernel
private theorem c61_33_11 : NatSpan (Cell row061 187244 1) 33 11 := @natSpan_join (Cell row061 187244 1) 33 5 6 c61_33_5 c61_38_6
private theorem c61_22_22 : NatSpan (Cell row061 187244 1) 22 22 := @natSpan_join (Cell row061 187244 1) 22 11 11 c61_22_11 c61_33_11
private theorem c61_0_44 : NatSpan (Cell row061 187244 1) 0 44 := @natSpan_join (Cell row061 187244 1) 0 22 22 c61_0_22 c61_22_22
private theorem c61_44_5 : NatSpan (Cell row061 187244 1) 44 5 := by decide +kernel
private theorem c61_49_6 : NatSpan (Cell row061 187244 1) 49 6 := by decide +kernel
private theorem c61_44_11 : NatSpan (Cell row061 187244 1) 44 11 := @natSpan_join (Cell row061 187244 1) 44 5 6 c61_44_5 c61_49_6
private theorem c61_55_5 : NatSpan (Cell row061 187244 1) 55 5 := by decide +kernel
private theorem c61_60_6 : NatSpan (Cell row061 187244 1) 60 6 := by decide +kernel
private theorem c61_55_11 : NatSpan (Cell row061 187244 1) 55 11 := @natSpan_join (Cell row061 187244 1) 55 5 6 c61_55_5 c61_60_6
private theorem c61_44_22 : NatSpan (Cell row061 187244 1) 44 22 := @natSpan_join (Cell row061 187244 1) 44 11 11 c61_44_11 c61_55_11
private theorem c61_66_5 : NatSpan (Cell row061 187244 1) 66 5 := by decide +kernel
private theorem c61_71_6 : NatSpan (Cell row061 187244 1) 71 6 := by decide +kernel
private theorem c61_66_11 : NatSpan (Cell row061 187244 1) 66 11 := @natSpan_join (Cell row061 187244 1) 66 5 6 c61_66_5 c61_71_6
private theorem c61_77_5 : NatSpan (Cell row061 187244 1) 77 5 := by decide +kernel
private theorem c61_82_6 : NatSpan (Cell row061 187244 1) 82 6 := by decide +kernel
private theorem c61_77_11 : NatSpan (Cell row061 187244 1) 77 11 := @natSpan_join (Cell row061 187244 1) 77 5 6 c61_77_5 c61_82_6
private theorem c61_66_22 : NatSpan (Cell row061 187244 1) 66 22 := @natSpan_join (Cell row061 187244 1) 66 11 11 c61_66_11 c61_77_11
private theorem c61_44_44 : NatSpan (Cell row061 187244 1) 44 44 := @natSpan_join (Cell row061 187244 1) 44 22 22 c61_44_22 c61_66_22
private theorem c61_0_88 : NatSpan (Cell row061 187244 1) 0 88 := @natSpan_join (Cell row061 187244 1) 0 44 44 c61_0_44 c61_44_44
theorem romRow061 : ∀ j : Fin 88, Cell row061 187244 1 j.val := natSpan_zero c61_0_88
private theorem c62_0_6 : NatSpan (Cell row062 187596 1) 0 6 := by decide +kernel
private theorem c62_6_7 : NatSpan (Cell row062 187596 1) 6 7 := by decide +kernel
private theorem c62_0_13 : NatSpan (Cell row062 187596 1) 0 13 := @natSpan_join (Cell row062 187596 1) 0 6 7 c62_0_6 c62_6_7
private theorem c62_13_6 : NatSpan (Cell row062 187596 1) 13 6 := by decide +kernel
private theorem c62_19_7 : NatSpan (Cell row062 187596 1) 19 7 := by decide +kernel
private theorem c62_13_13 : NatSpan (Cell row062 187596 1) 13 13 := @natSpan_join (Cell row062 187596 1) 13 6 7 c62_13_6 c62_19_7
private theorem c62_0_26 : NatSpan (Cell row062 187596 1) 0 26 := @natSpan_join (Cell row062 187596 1) 0 13 13 c62_0_13 c62_13_13
private theorem c62_26_6 : NatSpan (Cell row062 187596 1) 26 6 := by decide +kernel
private theorem c62_32_7 : NatSpan (Cell row062 187596 1) 32 7 := by decide +kernel
private theorem c62_26_13 : NatSpan (Cell row062 187596 1) 26 13 := @natSpan_join (Cell row062 187596 1) 26 6 7 c62_26_6 c62_32_7
private theorem c62_39_7 : NatSpan (Cell row062 187596 1) 39 7 := by decide +kernel
private theorem c62_46_7 : NatSpan (Cell row062 187596 1) 46 7 := by decide +kernel
private theorem c62_39_14 : NatSpan (Cell row062 187596 1) 39 14 := @natSpan_join (Cell row062 187596 1) 39 7 7 c62_39_7 c62_46_7
private theorem c62_26_27 : NatSpan (Cell row062 187596 1) 26 27 := @natSpan_join (Cell row062 187596 1) 26 13 14 c62_26_13 c62_39_14
private theorem c62_0_53 : NatSpan (Cell row062 187596 1) 0 53 := @natSpan_join (Cell row062 187596 1) 0 26 27 c62_0_26 c62_26_27
private theorem c62_53_6 : NatSpan (Cell row062 187596 1) 53 6 := by decide +kernel
private theorem c62_59_7 : NatSpan (Cell row062 187596 1) 59 7 := by decide +kernel
private theorem c62_53_13 : NatSpan (Cell row062 187596 1) 53 13 := @natSpan_join (Cell row062 187596 1) 53 6 7 c62_53_6 c62_59_7
private theorem c62_66_6 : NatSpan (Cell row062 187596 1) 66 6 := by decide +kernel
private theorem c62_72_7 : NatSpan (Cell row062 187596 1) 72 7 := by decide +kernel
private theorem c62_66_13 : NatSpan (Cell row062 187596 1) 66 13 := @natSpan_join (Cell row062 187596 1) 66 6 7 c62_66_6 c62_72_7
private theorem c62_53_26 : NatSpan (Cell row062 187596 1) 53 26 := @natSpan_join (Cell row062 187596 1) 53 13 13 c62_53_13 c62_66_13
private theorem c62_79_6 : NatSpan (Cell row062 187596 1) 79 6 := by decide +kernel
private theorem c62_85_7 : NatSpan (Cell row062 187596 1) 85 7 := by decide +kernel
private theorem c62_79_13 : NatSpan (Cell row062 187596 1) 79 13 := @natSpan_join (Cell row062 187596 1) 79 6 7 c62_79_6 c62_85_7
private theorem c62_92_7 : NatSpan (Cell row062 187596 1) 92 7 := by decide +kernel
private theorem c62_99_7 : NatSpan (Cell row062 187596 1) 99 7 := by decide +kernel
private theorem c62_92_14 : NatSpan (Cell row062 187596 1) 92 14 := @natSpan_join (Cell row062 187596 1) 92 7 7 c62_92_7 c62_99_7
private theorem c62_79_27 : NatSpan (Cell row062 187596 1) 79 27 := @natSpan_join (Cell row062 187596 1) 79 13 14 c62_79_13 c62_92_14
private theorem c62_53_53 : NatSpan (Cell row062 187596 1) 53 53 := @natSpan_join (Cell row062 187596 1) 53 26 27 c62_53_26 c62_79_27
private theorem c62_0_106 : NatSpan (Cell row062 187596 1) 0 106 := @natSpan_join (Cell row062 187596 1) 0 53 53 c62_0_53 c62_53_53
theorem romRow062 : ∀ j : Fin 106, Cell row062 187596 1 j.val := natSpan_zero c62_0_106
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
