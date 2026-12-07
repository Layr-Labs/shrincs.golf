import ShrincsGolfCandidate.M167_2832.PairDPReplay2_1
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_2
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_3
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_4
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_5
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_6
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_7
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_8
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_9
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_10
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay2
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA

theorem pairDPVal_15 : pairDPVal 15 = 628688055125829658250315 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 1 + 9 by rfl, iterMidOpt_add, PairDPReplay2_1.step_15_0_1]
  rw [show (9 : Nat) = 1 + 8 by rfl, iterMidOpt_add, PairDPReplay2_2.step_15_1_2]
  rw [show (8 : Nat) = 1 + 7 by rfl, iterMidOpt_add, PairDPReplay2_3.step_15_2_3]
  rw [show (7 : Nat) = 1 + 6 by rfl, iterMidOpt_add, PairDPReplay2_4.step_15_3_4]
  rw [show (6 : Nat) = 1 + 5 by rfl, iterMidOpt_add, PairDPReplay2_5.step_15_4_5]
  rw [show (5 : Nat) = 1 + 4 by rfl, iterMidOpt_add, PairDPReplay2_6.step_15_5_6]
  rw [show (4 : Nat) = 1 + 3 by rfl, iterMidOpt_add, PairDPReplay2_7.step_15_6_7]
  rw [show (3 : Nat) = 1 + 2 by rfl, iterMidOpt_add, PairDPReplay2_8.step_15_7_8]
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, PairDPReplay2_9.step_15_8_9]
  rw [PairDPReplay2_10.step_15_9_10]
  exact PairDPReplay2_r.root_15

end ShrincsGolfCandidate.M167_2832.PairDPReplay2
