import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Cell
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R000
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R000
import ShrincsGolfCandidate.Caps2833.WotsRank.Rows.R000

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
private theorem c0_0_1 : NatSpan (Cell row000 0 1) 0 1 := by decide +kernel
theorem romRow000 : ∀ j : Fin 1, Cell row000 0 1 j.val := natSpan_zero c0_0_1
private theorem c1_0_5 : NatSpan (Cell row001 4 1) 0 5 := by decide +kernel
private theorem c1_5_5 : NatSpan (Cell row001 4 1) 5 5 := by decide +kernel
private theorem c1_0_10 : NatSpan (Cell row001 4 1) 0 10 := @natSpan_join (Cell row001 4 1) 0 5 5 c1_0_5 c1_5_5
private theorem c1_10_5 : NatSpan (Cell row001 4 1) 10 5 := by decide +kernel
private theorem c1_15_6 : NatSpan (Cell row001 4 1) 15 6 := by decide +kernel
private theorem c1_10_11 : NatSpan (Cell row001 4 1) 10 11 := @natSpan_join (Cell row001 4 1) 10 5 6 c1_10_5 c1_15_6
private theorem c1_0_21 : NatSpan (Cell row001 4 1) 0 21 := @natSpan_join (Cell row001 4 1) 0 10 11 c1_0_10 c1_10_11
theorem romRow001 : ∀ j : Fin 21, Cell row001 4 1 j.val := natSpan_zero c1_0_21
private theorem c2_0_5 : NatSpan (Cell row002 88 1) 0 5 := by decide +kernel
private theorem c2_5_5 : NatSpan (Cell row002 88 1) 5 5 := by decide +kernel
private theorem c2_0_10 : NatSpan (Cell row002 88 1) 0 10 := @natSpan_join (Cell row002 88 1) 0 5 5 c2_0_5 c2_5_5
private theorem c2_10_5 : NatSpan (Cell row002 88 1) 10 5 := by decide +kernel
private theorem c2_15_6 : NatSpan (Cell row002 88 1) 15 6 := by decide +kernel
private theorem c2_10_11 : NatSpan (Cell row002 88 1) 10 11 := @natSpan_join (Cell row002 88 1) 10 5 6 c2_10_5 c2_15_6
private theorem c2_0_21 : NatSpan (Cell row002 88 1) 0 21 := @natSpan_join (Cell row002 88 1) 0 10 11 c2_0_10 c2_10_11
private theorem c2_21_5 : NatSpan (Cell row002 88 1) 21 5 := by decide +kernel
private theorem c2_26_5 : NatSpan (Cell row002 88 1) 26 5 := by decide +kernel
private theorem c2_21_10 : NatSpan (Cell row002 88 1) 21 10 := @natSpan_join (Cell row002 88 1) 21 5 5 c2_21_5 c2_26_5
private theorem c2_31_5 : NatSpan (Cell row002 88 1) 31 5 := by decide +kernel
private theorem c2_36_6 : NatSpan (Cell row002 88 1) 36 6 := by decide +kernel
private theorem c2_31_11 : NatSpan (Cell row002 88 1) 31 11 := @natSpan_join (Cell row002 88 1) 31 5 6 c2_31_5 c2_36_6
private theorem c2_21_21 : NatSpan (Cell row002 88 1) 21 21 := @natSpan_join (Cell row002 88 1) 21 10 11 c2_21_10 c2_31_11
private theorem c2_0_42 : NatSpan (Cell row002 88 1) 0 42 := @natSpan_join (Cell row002 88 1) 0 21 21 c2_0_21 c2_21_21
theorem romRow002 : ∀ j : Fin 42, Cell row002 88 1 j.val := natSpan_zero c2_0_42
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
