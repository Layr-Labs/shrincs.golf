import ShrincsGolfCandidate.M167_2832.PairDPReplay0_1_5
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_6
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_7
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_8
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_9a
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_9b
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_10b
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_11a
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_11b
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_11c
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA

theorem pairDPVal_1 : pairDPVal 1 = 1 := PairDPReplay0_1_5.pairDPVal_1
theorem pairDPVal_2 : pairDPVal 2 = 529344072557568 := PairDPReplay0_1_5.pairDPVal_2
theorem pairDPVal_3 : pairDPVal 3 = 10804316259144273 := PairDPReplay0_1_5.pairDPVal_3
theorem pairDPVal_4 : pairDPVal 4 = 119273966293311603 := PairDPReplay0_1_5.pairDPVal_4
theorem pairDPVal_5 : pairDPVal 5 = 935946962526426389 := PairDPReplay0_1_5.pairDPVal_5
theorem pairDPVal_6 : pairDPVal 6 = 5827635923655938300 := PairDPReplay0_6.pairDPVal_6
theorem pairDPVal_7 : pairDPVal 7 = 30562933225860856650 := PairDPReplay0_7.pairDPVal_7
theorem pairDPVal_8 : pairDPVal 8 = 140159770370780881572 := PairDPReplay0_8.pairDPVal_8

theorem pairDPVal_9 : pairDPVal 9 = 576636065761644827435 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 5 + 5 by rfl, iterMidOpt_add, PairDPReplay0_9a.step_9_0_5]
  exact PairDPReplay0_9b.root_9

theorem pairDPVal_10 : pairDPVal 10 = 2168144535694927833306 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 5 + 5 by rfl, iterMidOpt_add, PairDPReplay0_10a.step_10_0_5]
  exact PairDPReplay0_10b.root_10

theorem pairDPVal_11 : pairDPVal 11 = 7555487416861877029229 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 4 + (4 + 2) by rfl, iterMidOpt_add, PairDPReplay0_11a.step_11_0_4,
      iterMidOpt_add, PairDPReplay0_11b.step_11_4_8]
  exact PairDPReplay0_11c.root_11

end ShrincsGolfCandidate.M167_2832.PairDPReplay0
