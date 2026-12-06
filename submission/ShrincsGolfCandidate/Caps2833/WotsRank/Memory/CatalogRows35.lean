import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R105
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R105
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R105

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c105_0_8 : NatSpan (Cell row105 350552 1) 0 8 := by decide +kernel
private theorem c105_8_8 : NatSpan (Cell row105 350552 1) 8 8 := by decide +kernel
private theorem c105_0_16 : NatSpan (Cell row105 350552 1) 0 16 := @natSpan_join (Cell row105 350552 1) 0 8 8 c105_0_8 c105_8_8
private theorem c105_16_8 : NatSpan (Cell row105 350552 1) 16 8 := by decide +kernel
private theorem c105_24_4 : NatSpan (Cell row105 350552 1) 24 4 := by decide +kernel
private theorem c105_28_5 : NatSpan (Cell row105 350552 1) 28 5 := by decide +kernel
private theorem c105_24_9 : NatSpan (Cell row105 350552 1) 24 9 := @natSpan_join (Cell row105 350552 1) 24 4 5 c105_24_4 c105_28_5
private theorem c105_16_17 : NatSpan (Cell row105 350552 1) 16 17 := @natSpan_join (Cell row105 350552 1) 16 8 9 c105_16_8 c105_24_9
private theorem c105_0_33 : NatSpan (Cell row105 350552 1) 0 33 := @natSpan_join (Cell row105 350552 1) 0 16 17 c105_0_16 c105_16_17
theorem romRow105 : ∀ j : Fin 33, Cell row105 350552 1 j.val := natSpan_zero c105_0_33
private theorem c106_0_8 : NatSpan (Cell row106 350684 1) 0 8 := by decide +kernel
private theorem c106_8_8 : NatSpan (Cell row106 350684 1) 8 8 := by decide +kernel
private theorem c106_0_16 : NatSpan (Cell row106 350684 1) 0 16 := @natSpan_join (Cell row106 350684 1) 0 8 8 c106_0_8 c106_8_8
private theorem c106_16_8 : NatSpan (Cell row106 350684 1) 16 8 := by decide +kernel
private theorem c106_24_4 : NatSpan (Cell row106 350684 1) 24 4 := by decide +kernel
private theorem c106_28_5 : NatSpan (Cell row106 350684 1) 28 5 := by decide +kernel
private theorem c106_24_9 : NatSpan (Cell row106 350684 1) 24 9 := @natSpan_join (Cell row106 350684 1) 24 4 5 c106_24_4 c106_28_5
private theorem c106_16_17 : NatSpan (Cell row106 350684 1) 16 17 := @natSpan_join (Cell row106 350684 1) 16 8 9 c106_16_8 c106_24_9
private theorem c106_0_33 : NatSpan (Cell row106 350684 1) 0 33 := @natSpan_join (Cell row106 350684 1) 0 16 17 c106_0_16 c106_16_17
private theorem c106_33_8 : NatSpan (Cell row106 350684 1) 33 8 := by decide +kernel
private theorem c106_41_8 : NatSpan (Cell row106 350684 1) 41 8 := by decide +kernel
private theorem c106_33_16 : NatSpan (Cell row106 350684 1) 33 16 := @natSpan_join (Cell row106 350684 1) 33 8 8 c106_33_8 c106_41_8
private theorem c106_49_8 : NatSpan (Cell row106 350684 1) 49 8 := by decide +kernel
private theorem c106_57_4 : NatSpan (Cell row106 350684 1) 57 4 := by decide +kernel
private theorem c106_61_5 : NatSpan (Cell row106 350684 1) 61 5 := by decide +kernel
private theorem c106_57_9 : NatSpan (Cell row106 350684 1) 57 9 := @natSpan_join (Cell row106 350684 1) 57 4 5 c106_57_4 c106_61_5
private theorem c106_49_17 : NatSpan (Cell row106 350684 1) 49 17 := @natSpan_join (Cell row106 350684 1) 49 8 9 c106_49_8 c106_57_9
private theorem c106_33_33 : NatSpan (Cell row106 350684 1) 33 33 := @natSpan_join (Cell row106 350684 1) 33 16 17 c106_33_16 c106_49_17
private theorem c106_0_66 : NatSpan (Cell row106 350684 1) 0 66 := @natSpan_join (Cell row106 350684 1) 0 33 33 c106_0_33 c106_33_33
theorem romRow106 : ∀ j : Fin 66, Cell row106 350684 1 j.val := natSpan_zero c106_0_66
private theorem c107_0_6 : NatSpan (Cell row107 350948 1) 0 6 := by decide +kernel
private theorem c107_6_6 : NatSpan (Cell row107 350948 1) 6 6 := by decide +kernel
private theorem c107_0_12 : NatSpan (Cell row107 350948 1) 0 12 := @natSpan_join (Cell row107 350948 1) 0 6 6 c107_0_6 c107_6_6
private theorem c107_12_6 : NatSpan (Cell row107 350948 1) 12 6 := by decide +kernel
private theorem c107_18_6 : NatSpan (Cell row107 350948 1) 18 6 := by decide +kernel
private theorem c107_12_12 : NatSpan (Cell row107 350948 1) 12 12 := @natSpan_join (Cell row107 350948 1) 12 6 6 c107_12_6 c107_18_6
private theorem c107_0_24 : NatSpan (Cell row107 350948 1) 0 24 := @natSpan_join (Cell row107 350948 1) 0 12 12 c107_0_12 c107_12_12
private theorem c107_24_6 : NatSpan (Cell row107 350948 1) 24 6 := by decide +kernel
private theorem c107_30_6 : NatSpan (Cell row107 350948 1) 30 6 := by decide +kernel
private theorem c107_24_12 : NatSpan (Cell row107 350948 1) 24 12 := @natSpan_join (Cell row107 350948 1) 24 6 6 c107_24_6 c107_30_6
private theorem c107_36_6 : NatSpan (Cell row107 350948 1) 36 6 := by decide +kernel
private theorem c107_42_7 : NatSpan (Cell row107 350948 1) 42 7 := by decide +kernel
private theorem c107_36_13 : NatSpan (Cell row107 350948 1) 36 13 := @natSpan_join (Cell row107 350948 1) 36 6 7 c107_36_6 c107_42_7
private theorem c107_24_25 : NatSpan (Cell row107 350948 1) 24 25 := @natSpan_join (Cell row107 350948 1) 24 12 13 c107_24_12 c107_36_13
private theorem c107_0_49 : NatSpan (Cell row107 350948 1) 0 49 := @natSpan_join (Cell row107 350948 1) 0 24 25 c107_0_24 c107_24_25
private theorem c107_49_6 : NatSpan (Cell row107 350948 1) 49 6 := by decide +kernel
private theorem c107_55_6 : NatSpan (Cell row107 350948 1) 55 6 := by decide +kernel
private theorem c107_49_12 : NatSpan (Cell row107 350948 1) 49 12 := @natSpan_join (Cell row107 350948 1) 49 6 6 c107_49_6 c107_55_6
private theorem c107_61_6 : NatSpan (Cell row107 350948 1) 61 6 := by decide +kernel
private theorem c107_67_6 : NatSpan (Cell row107 350948 1) 67 6 := by decide +kernel
private theorem c107_61_12 : NatSpan (Cell row107 350948 1) 61 12 := @natSpan_join (Cell row107 350948 1) 61 6 6 c107_61_6 c107_67_6
private theorem c107_49_24 : NatSpan (Cell row107 350948 1) 49 24 := @natSpan_join (Cell row107 350948 1) 49 12 12 c107_49_12 c107_61_12
private theorem c107_73_6 : NatSpan (Cell row107 350948 1) 73 6 := by decide +kernel
private theorem c107_79_6 : NatSpan (Cell row107 350948 1) 79 6 := by decide +kernel
private theorem c107_73_12 : NatSpan (Cell row107 350948 1) 73 12 := @natSpan_join (Cell row107 350948 1) 73 6 6 c107_73_6 c107_79_6
private theorem c107_85_6 : NatSpan (Cell row107 350948 1) 85 6 := by decide +kernel
private theorem c107_91_7 : NatSpan (Cell row107 350948 1) 91 7 := by decide +kernel
private theorem c107_85_13 : NatSpan (Cell row107 350948 1) 85 13 := @natSpan_join (Cell row107 350948 1) 85 6 7 c107_85_6 c107_91_7
private theorem c107_73_25 : NatSpan (Cell row107 350948 1) 73 25 := @natSpan_join (Cell row107 350948 1) 73 12 13 c107_73_12 c107_85_13
private theorem c107_49_49 : NatSpan (Cell row107 350948 1) 49 49 := @natSpan_join (Cell row107 350948 1) 49 24 25 c107_49_24 c107_73_25
private theorem c107_0_98 : NatSpan (Cell row107 350948 1) 0 98 := @natSpan_join (Cell row107 350948 1) 0 49 49 c107_0_49 c107_49_49
theorem romRow107 : ∀ j : Fin 98, Cell row107 350948 1 j.val := natSpan_zero c107_0_98
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
