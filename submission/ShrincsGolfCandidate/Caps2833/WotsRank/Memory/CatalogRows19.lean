import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R057
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R057
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R057

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c57_0_4 : NatSpan (Cell row057 186532 1) 0 4 := by decide +kernel
private theorem c57_4_5 : NatSpan (Cell row057 186532 1) 4 5 := by decide +kernel
private theorem c57_0_9 : NatSpan (Cell row057 186532 1) 0 9 := @natSpan_join (Cell row057 186532 1) 0 4 5 c57_0_4 c57_4_5
private theorem c57_9_4 : NatSpan (Cell row057 186532 1) 9 4 := by decide +kernel
private theorem c57_13_5 : NatSpan (Cell row057 186532 1) 13 5 := by decide +kernel
private theorem c57_9_9 : NatSpan (Cell row057 186532 1) 9 9 := @natSpan_join (Cell row057 186532 1) 9 4 5 c57_9_4 c57_13_5
private theorem c57_0_18 : NatSpan (Cell row057 186532 1) 0 18 := @natSpan_join (Cell row057 186532 1) 0 9 9 c57_0_9 c57_9_9
theorem romRow057 : ∀ j : Fin 18, Cell row057 186532 1 j.val := natSpan_zero c57_0_18
private theorem c58_0_4 : NatSpan (Cell row058 186604 1) 0 4 := by decide +kernel
private theorem c58_4_5 : NatSpan (Cell row058 186604 1) 4 5 := by decide +kernel
private theorem c58_0_9 : NatSpan (Cell row058 186604 1) 0 9 := @natSpan_join (Cell row058 186604 1) 0 4 5 c58_0_4 c58_4_5
private theorem c58_9_4 : NatSpan (Cell row058 186604 1) 9 4 := by decide +kernel
private theorem c58_13_5 : NatSpan (Cell row058 186604 1) 13 5 := by decide +kernel
private theorem c58_9_9 : NatSpan (Cell row058 186604 1) 9 9 := @natSpan_join (Cell row058 186604 1) 9 4 5 c58_9_4 c58_13_5
private theorem c58_0_18 : NatSpan (Cell row058 186604 1) 0 18 := @natSpan_join (Cell row058 186604 1) 0 9 9 c58_0_9 c58_9_9
private theorem c58_18_4 : NatSpan (Cell row058 186604 1) 18 4 := by decide +kernel
private theorem c58_22_5 : NatSpan (Cell row058 186604 1) 22 5 := by decide +kernel
private theorem c58_18_9 : NatSpan (Cell row058 186604 1) 18 9 := @natSpan_join (Cell row058 186604 1) 18 4 5 c58_18_4 c58_22_5
private theorem c58_27_4 : NatSpan (Cell row058 186604 1) 27 4 := by decide +kernel
private theorem c58_31_5 : NatSpan (Cell row058 186604 1) 31 5 := by decide +kernel
private theorem c58_27_9 : NatSpan (Cell row058 186604 1) 27 9 := @natSpan_join (Cell row058 186604 1) 27 4 5 c58_27_4 c58_31_5
private theorem c58_18_18 : NatSpan (Cell row058 186604 1) 18 18 := @natSpan_join (Cell row058 186604 1) 18 9 9 c58_18_9 c58_27_9
private theorem c58_0_36 : NatSpan (Cell row058 186604 1) 0 36 := @natSpan_join (Cell row058 186604 1) 0 18 18 c58_0_18 c58_18_18
theorem romRow058 : ∀ j : Fin 36, Cell row058 186604 1 j.val := natSpan_zero c58_0_36
private theorem c59_0_6 : NatSpan (Cell row059 186748 1) 0 6 := by decide +kernel
private theorem c59_6_7 : NatSpan (Cell row059 186748 1) 6 7 := by decide +kernel
private theorem c59_0_13 : NatSpan (Cell row059 186748 1) 0 13 := @natSpan_join (Cell row059 186748 1) 0 6 7 c59_0_6 c59_6_7
private theorem c59_13_6 : NatSpan (Cell row059 186748 1) 13 6 := by decide +kernel
private theorem c59_19_7 : NatSpan (Cell row059 186748 1) 19 7 := by decide +kernel
private theorem c59_13_13 : NatSpan (Cell row059 186748 1) 13 13 := @natSpan_join (Cell row059 186748 1) 13 6 7 c59_13_6 c59_19_7
private theorem c59_0_26 : NatSpan (Cell row059 186748 1) 0 26 := @natSpan_join (Cell row059 186748 1) 0 13 13 c59_0_13 c59_13_13
private theorem c59_26_6 : NatSpan (Cell row059 186748 1) 26 6 := by decide +kernel
private theorem c59_32_7 : NatSpan (Cell row059 186748 1) 32 7 := by decide +kernel
private theorem c59_26_13 : NatSpan (Cell row059 186748 1) 26 13 := @natSpan_join (Cell row059 186748 1) 26 6 7 c59_26_6 c59_32_7
private theorem c59_39_7 : NatSpan (Cell row059 186748 1) 39 7 := by decide +kernel
private theorem c59_46_7 : NatSpan (Cell row059 186748 1) 46 7 := by decide +kernel
private theorem c59_39_14 : NatSpan (Cell row059 186748 1) 39 14 := @natSpan_join (Cell row059 186748 1) 39 7 7 c59_39_7 c59_46_7
private theorem c59_26_27 : NatSpan (Cell row059 186748 1) 26 27 := @natSpan_join (Cell row059 186748 1) 26 13 14 c59_26_13 c59_39_14
private theorem c59_0_53 : NatSpan (Cell row059 186748 1) 0 53 := @natSpan_join (Cell row059 186748 1) 0 26 27 c59_0_26 c59_26_27
theorem romRow059 : ∀ j : Fin 53, Cell row059 186748 1 j.val := natSpan_zero c59_0_53
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
