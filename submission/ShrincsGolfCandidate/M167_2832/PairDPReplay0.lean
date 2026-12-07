import ShrincsGolfCandidate.M167_2832.PairDPReplay0_1_5
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_6
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_7
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_8
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_9a
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_9b
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_10b
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_10c
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_11a
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_11b
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_11c
import ShrincsGolfCandidate.M167_2832.PairDPReplay0_11d
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA

theorem pairDPVal_1 : pairDPVal 1 = 1 := PairDPReplay0_1_5.pairDPVal_1
theorem pairDPVal_2 : pairDPVal 2 = 945912609044491 := PairDPReplay0_1_5.pairDPVal_2
theorem pairDPVal_3 : pairDPVal 3 = 18023676835325000 := PairDPReplay0_1_5.pairDPVal_3
theorem pairDPVal_4 : pairDPVal 4 = 187181903963340149 := PairDPReplay0_1_5.pairDPVal_4
theorem pairDPVal_5 : pairDPVal 5 = 1385799721858235520 := PairDPReplay0_1_5.pairDPVal_5
theorem pairDPVal_6 : pairDPVal 6 = 8150091643905366206 := PairDPReplay0_6.pairDPVal_6
theorem pairDPVal_7 : pairDPVal 7 = 40390863661892548967 := PairDPReplay0_7.pairDPVal_7
theorem pairDPVal_8 : pairDPVal 8 = 175070751049422293887 := PairDPReplay0_8.pairDPVal_8

theorem pairDPVal_9 : pairDPVal 9 = 680819398005049573220 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 5 + 5 by rfl, iterMidOpt_add, PairDPReplay0_9a.step_9_0_5]
  exact PairDPReplay0_9b.root_9

theorem pairDPVal_10 : pairDPVal 10 = 2419764885966399094646 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 4 + (4 + 2) by rfl, iterMidOpt_add, PairDPReplay0_10a.step_10_0_4,
      iterMidOpt_add, PairDPReplay0_10b.step_10_4_8]
  exact PairDPReplay0_10c.root_10

theorem pairDPVal_11 : pairDPVal 11 = 7970795723561436952719 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 3 + 7 by rfl, iterMidOpt_add, PairDPReplay0_11a.step_11_0_3,
      show (7 : Nat) = 3 + 4 by rfl, iterMidOpt_add, PairDPReplay0_11b.step_11_3_6,
      show (4 : Nat) = 3 + 1 by rfl, iterMidOpt_add, PairDPReplay0_11c.step_11_6_9]
  exact PairDPReplay0_11d.root_11

end ShrincsGolfCandidate.M167_2832.PairDPReplay0
