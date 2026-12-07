import ShrincsGolfCandidate.M167_2832.PairDPReplay1_12_2
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_12_4
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_12_6
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_12_8
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_12_10
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_12r
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_1
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_2
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_3
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_4
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_5
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_6
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_7
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_8
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_9
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_10
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_13r
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_1
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_2
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_3
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_4
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_5
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_6
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_7
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_8
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_9
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_10
import ShrincsGolfCandidate.M167_2832.PairDPReplay1_14r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA

theorem pairDPVal_12 : pairDPVal 12 = 34462613392471979361079 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 2 + 8 by rfl, iterMidOpt_add, PairDPReplay1_12_2.step_12_0_2,
      show (8 : Nat) = 2 + 6 by rfl, iterMidOpt_add, PairDPReplay1_12_4.step_12_2_4,
      show (6 : Nat) = 2 + 4 by rfl, iterMidOpt_add, PairDPReplay1_12_6.step_12_4_6,
      show (4 : Nat) = 2 + 2 by rfl, iterMidOpt_add, PairDPReplay1_12_8.step_12_6_8,
      PairDPReplay1_12_10.step_12_8_10]
  exact PairDPReplay1_12r.root_12

theorem pairDPVal_13 : pairDPVal 13 = 99859993768171750238062 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 1 + 9 by rfl, iterMidOpt_add, PairDPReplay1_13_1.step_13_0_1]
  rw [show (9 : Nat) = 1 + 8 by rfl, iterMidOpt_add, PairDPReplay1_13_2.step_13_1_2]
  rw [show (8 : Nat) = 1 + 7 by rfl, iterMidOpt_add, PairDPReplay1_13_3.step_13_2_3]
  rw [show (7 : Nat) = 1 + 6 by rfl, iterMidOpt_add, PairDPReplay1_13_4.step_13_3_4]
  rw [show (6 : Nat) = 1 + 5 by rfl, iterMidOpt_add, PairDPReplay1_13_5.step_13_4_5]
  rw [show (5 : Nat) = 1 + 4 by rfl, iterMidOpt_add, PairDPReplay1_13_6.step_13_5_6]
  rw [show (4 : Nat) = 1 + 3 by rfl, iterMidOpt_add, PairDPReplay1_13_7.step_13_6_7]
  rw [show (3 : Nat) = 1 + 2 by rfl, iterMidOpt_add, PairDPReplay1_13_8.step_13_7_8]
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, PairDPReplay1_13_9.step_13_8_9]
  rw [PairDPReplay1_13_10.step_13_9_10]
  exact PairDPReplay1_13r.root_13

theorem pairDPVal_14 : pairDPVal 14 = 275102692651560425790476 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 1 + 9 by rfl, iterMidOpt_add, PairDPReplay1_14_1.step_14_0_1]
  rw [show (9 : Nat) = 1 + 8 by rfl, iterMidOpt_add, PairDPReplay1_14_2.step_14_1_2]
  rw [show (8 : Nat) = 1 + 7 by rfl, iterMidOpt_add, PairDPReplay1_14_3.step_14_2_3]
  rw [show (7 : Nat) = 1 + 6 by rfl, iterMidOpt_add, PairDPReplay1_14_4.step_14_3_4]
  rw [show (6 : Nat) = 1 + 5 by rfl, iterMidOpt_add, PairDPReplay1_14_5.step_14_4_5]
  rw [show (5 : Nat) = 1 + 4 by rfl, iterMidOpt_add, PairDPReplay1_14_6.step_14_5_6]
  rw [show (4 : Nat) = 1 + 3 by rfl, iterMidOpt_add, PairDPReplay1_14_7.step_14_6_7]
  rw [show (3 : Nat) = 1 + 2 by rfl, iterMidOpt_add, PairDPReplay1_14_8.step_14_7_8]
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, PairDPReplay1_14_9.step_14_8_9]
  rw [PairDPReplay1_14_10.step_14_9_10]
  exact PairDPReplay1_14r.root_14

end ShrincsGolfCandidate.M167_2832.PairDPReplay1
