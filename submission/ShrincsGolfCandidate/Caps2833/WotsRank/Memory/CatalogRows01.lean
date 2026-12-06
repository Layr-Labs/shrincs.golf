import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R003
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R003
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R003

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c3_0_7 : NatSpan (Cell row003 256 1) 0 7 := by decide +kernel
private theorem c3_7_8 : NatSpan (Cell row003 256 1) 7 8 := by decide +kernel
private theorem c3_0_15 : NatSpan (Cell row003 256 1) 0 15 := @natSpan_join (Cell row003 256 1) 0 7 8 c3_0_7 c3_7_8
private theorem c3_15_8 : NatSpan (Cell row003 256 1) 15 8 := by decide +kernel
private theorem c3_23_8 : NatSpan (Cell row003 256 1) 23 8 := by decide +kernel
private theorem c3_15_16 : NatSpan (Cell row003 256 1) 15 16 := @natSpan_join (Cell row003 256 1) 15 8 8 c3_15_8 c3_23_8
private theorem c3_0_31 : NatSpan (Cell row003 256 1) 0 31 := @natSpan_join (Cell row003 256 1) 0 15 16 c3_0_15 c3_15_16
private theorem c3_31_7 : NatSpan (Cell row003 256 1) 31 7 := by decide +kernel
private theorem c3_38_8 : NatSpan (Cell row003 256 1) 38 8 := by decide +kernel
private theorem c3_31_15 : NatSpan (Cell row003 256 1) 31 15 := @natSpan_join (Cell row003 256 1) 31 7 8 c3_31_7 c3_38_8
private theorem c3_46_8 : NatSpan (Cell row003 256 1) 46 8 := by decide +kernel
private theorem c3_54_8 : NatSpan (Cell row003 256 1) 54 8 := by decide +kernel
private theorem c3_46_16 : NatSpan (Cell row003 256 1) 46 16 := @natSpan_join (Cell row003 256 1) 46 8 8 c3_46_8 c3_54_8
private theorem c3_31_31 : NatSpan (Cell row003 256 1) 31 31 := @natSpan_join (Cell row003 256 1) 31 15 16 c3_31_15 c3_46_16
private theorem c3_0_62 : NatSpan (Cell row003 256 1) 0 62 := @natSpan_join (Cell row003 256 1) 0 31 31 c3_0_31 c3_31_31
theorem romRow003 : ∀ j : Fin 62, Cell row003 256 1 j.val := natSpan_zero c3_0_62
private theorem c4_0_5 : NatSpan (Cell row004 504 1) 0 5 := by decide +kernel
private theorem c4_5_5 : NatSpan (Cell row004 504 1) 5 5 := by decide +kernel
private theorem c4_0_10 : NatSpan (Cell row004 504 1) 0 10 := @natSpan_join (Cell row004 504 1) 0 5 5 c4_0_5 c4_5_5
private theorem c4_10_5 : NatSpan (Cell row004 504 1) 10 5 := by decide +kernel
private theorem c4_15_5 : NatSpan (Cell row004 504 1) 15 5 := by decide +kernel
private theorem c4_10_10 : NatSpan (Cell row004 504 1) 10 10 := @natSpan_join (Cell row004 504 1) 10 5 5 c4_10_5 c4_15_5
private theorem c4_0_20 : NatSpan (Cell row004 504 1) 0 20 := @natSpan_join (Cell row004 504 1) 0 10 10 c4_0_10 c4_10_10
private theorem c4_20_5 : NatSpan (Cell row004 504 1) 20 5 := by decide +kernel
private theorem c4_25_5 : NatSpan (Cell row004 504 1) 25 5 := by decide +kernel
private theorem c4_20_10 : NatSpan (Cell row004 504 1) 20 10 := @natSpan_join (Cell row004 504 1) 20 5 5 c4_20_5 c4_25_5
private theorem c4_30_5 : NatSpan (Cell row004 504 1) 30 5 := by decide +kernel
private theorem c4_35_6 : NatSpan (Cell row004 504 1) 35 6 := by decide +kernel
private theorem c4_30_11 : NatSpan (Cell row004 504 1) 30 11 := @natSpan_join (Cell row004 504 1) 30 5 6 c4_30_5 c4_35_6
private theorem c4_20_21 : NatSpan (Cell row004 504 1) 20 21 := @natSpan_join (Cell row004 504 1) 20 10 11 c4_20_10 c4_30_11
private theorem c4_0_41 : NatSpan (Cell row004 504 1) 0 41 := @natSpan_join (Cell row004 504 1) 0 20 21 c4_0_20 c4_20_21
private theorem c4_41_5 : NatSpan (Cell row004 504 1) 41 5 := by decide +kernel
private theorem c4_46_5 : NatSpan (Cell row004 504 1) 46 5 := by decide +kernel
private theorem c4_41_10 : NatSpan (Cell row004 504 1) 41 10 := @natSpan_join (Cell row004 504 1) 41 5 5 c4_41_5 c4_46_5
private theorem c4_51_5 : NatSpan (Cell row004 504 1) 51 5 := by decide +kernel
private theorem c4_56_6 : NatSpan (Cell row004 504 1) 56 6 := by decide +kernel
private theorem c4_51_11 : NatSpan (Cell row004 504 1) 51 11 := @natSpan_join (Cell row004 504 1) 51 5 6 c4_51_5 c4_56_6
private theorem c4_41_21 : NatSpan (Cell row004 504 1) 41 21 := @natSpan_join (Cell row004 504 1) 41 10 11 c4_41_10 c4_51_11
private theorem c4_62_5 : NatSpan (Cell row004 504 1) 62 5 := by decide +kernel
private theorem c4_67_5 : NatSpan (Cell row004 504 1) 67 5 := by decide +kernel
private theorem c4_62_10 : NatSpan (Cell row004 504 1) 62 10 := @natSpan_join (Cell row004 504 1) 62 5 5 c4_62_5 c4_67_5
private theorem c4_72_5 : NatSpan (Cell row004 504 1) 72 5 := by decide +kernel
private theorem c4_77_6 : NatSpan (Cell row004 504 1) 77 6 := by decide +kernel
private theorem c4_72_11 : NatSpan (Cell row004 504 1) 72 11 := @natSpan_join (Cell row004 504 1) 72 5 6 c4_72_5 c4_77_6
private theorem c4_62_21 : NatSpan (Cell row004 504 1) 62 21 := @natSpan_join (Cell row004 504 1) 62 10 11 c4_62_10 c4_72_11
private theorem c4_41_42 : NatSpan (Cell row004 504 1) 41 42 := @natSpan_join (Cell row004 504 1) 41 21 21 c4_41_21 c4_62_21
private theorem c4_0_83 : NatSpan (Cell row004 504 1) 0 83 := @natSpan_join (Cell row004 504 1) 0 41 42 c4_0_41 c4_41_42
theorem romRow004 : ∀ j : Fin 83, Cell row004 504 1 j.val := natSpan_zero c4_0_83
private theorem c5_0_6 : NatSpan (Cell row005 836 1) 0 6 := by decide +kernel
private theorem c5_6_6 : NatSpan (Cell row005 836 1) 6 6 := by decide +kernel
private theorem c5_0_12 : NatSpan (Cell row005 836 1) 0 12 := @natSpan_join (Cell row005 836 1) 0 6 6 c5_0_6 c5_6_6
private theorem c5_12_6 : NatSpan (Cell row005 836 1) 12 6 := by decide +kernel
private theorem c5_18_7 : NatSpan (Cell row005 836 1) 18 7 := by decide +kernel
private theorem c5_12_13 : NatSpan (Cell row005 836 1) 12 13 := @natSpan_join (Cell row005 836 1) 12 6 7 c5_12_6 c5_18_7
private theorem c5_0_25 : NatSpan (Cell row005 836 1) 0 25 := @natSpan_join (Cell row005 836 1) 0 12 13 c5_0_12 c5_12_13
private theorem c5_25_6 : NatSpan (Cell row005 836 1) 25 6 := by decide +kernel
private theorem c5_31_7 : NatSpan (Cell row005 836 1) 31 7 := by decide +kernel
private theorem c5_25_13 : NatSpan (Cell row005 836 1) 25 13 := @natSpan_join (Cell row005 836 1) 25 6 7 c5_25_6 c5_31_7
private theorem c5_38_6 : NatSpan (Cell row005 836 1) 38 6 := by decide +kernel
private theorem c5_44_7 : NatSpan (Cell row005 836 1) 44 7 := by decide +kernel
private theorem c5_38_13 : NatSpan (Cell row005 836 1) 38 13 := @natSpan_join (Cell row005 836 1) 38 6 7 c5_38_6 c5_44_7
private theorem c5_25_26 : NatSpan (Cell row005 836 1) 25 26 := @natSpan_join (Cell row005 836 1) 25 13 13 c5_25_13 c5_38_13
private theorem c5_0_51 : NatSpan (Cell row005 836 1) 0 51 := @natSpan_join (Cell row005 836 1) 0 25 26 c5_0_25 c5_25_26
private theorem c5_51_6 : NatSpan (Cell row005 836 1) 51 6 := by decide +kernel
private theorem c5_57_7 : NatSpan (Cell row005 836 1) 57 7 := by decide +kernel
private theorem c5_51_13 : NatSpan (Cell row005 836 1) 51 13 := @natSpan_join (Cell row005 836 1) 51 6 7 c5_51_6 c5_57_7
private theorem c5_64_6 : NatSpan (Cell row005 836 1) 64 6 := by decide +kernel
private theorem c5_70_7 : NatSpan (Cell row005 836 1) 70 7 := by decide +kernel
private theorem c5_64_13 : NatSpan (Cell row005 836 1) 64 13 := @natSpan_join (Cell row005 836 1) 64 6 7 c5_64_6 c5_70_7
private theorem c5_51_26 : NatSpan (Cell row005 836 1) 51 26 := @natSpan_join (Cell row005 836 1) 51 13 13 c5_51_13 c5_64_13
private theorem c5_77_6 : NatSpan (Cell row005 836 1) 77 6 := by decide +kernel
private theorem c5_83_7 : NatSpan (Cell row005 836 1) 83 7 := by decide +kernel
private theorem c5_77_13 : NatSpan (Cell row005 836 1) 77 13 := @natSpan_join (Cell row005 836 1) 77 6 7 c5_77_6 c5_83_7
private theorem c5_90_6 : NatSpan (Cell row005 836 1) 90 6 := by decide +kernel
private theorem c5_96_7 : NatSpan (Cell row005 836 1) 96 7 := by decide +kernel
private theorem c5_90_13 : NatSpan (Cell row005 836 1) 90 13 := @natSpan_join (Cell row005 836 1) 90 6 7 c5_90_6 c5_96_7
private theorem c5_77_26 : NatSpan (Cell row005 836 1) 77 26 := @natSpan_join (Cell row005 836 1) 77 13 13 c5_77_13 c5_90_13
private theorem c5_51_52 : NatSpan (Cell row005 836 1) 51 52 := @natSpan_join (Cell row005 836 1) 51 26 26 c5_51_26 c5_77_26
private theorem c5_0_103 : NatSpan (Cell row005 836 1) 0 103 := @natSpan_join (Cell row005 836 1) 0 51 52 c5_0_51 c5_51_52
theorem romRow005 : ∀ j : Fin 103, Cell row005 836 1 j.val := natSpan_zero c5_0_103
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
