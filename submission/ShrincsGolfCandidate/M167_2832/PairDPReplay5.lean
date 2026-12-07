import ShrincsGolfCandidate.M167_2832.PairDPReplay5_1abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_2abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_3abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_4abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_5abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_6abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_7abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_8abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_9abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_10abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay5
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataD

private theorem step_18_1 : iterMidOpt 18 1 (initPairStateFast 18) = unpackCkpt 18 ck18_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_1abc.partA_vs PairDPReplay5_1abc.partA_v1 PairDPReplay5_1abc.part_v2_a PairDPReplay5_1abc.part_v2_b PairDPReplay5_1abc.part_v2_c)
private theorem step_18_2 : iterMidOpt 18 1 (unpackCkpt 18 ck18_1) = unpackCkpt 18 ck18_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_2abc.partA_vs PairDPReplay5_2abc.partA_v1 PairDPReplay5_2abc.part_v2_a PairDPReplay5_2abc.part_v2_b PairDPReplay5_2abc.part_v2_c)
private theorem step_18_3 : iterMidOpt 18 1 (unpackCkpt 18 ck18_2) = unpackCkpt 18 ck18_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_3abc.partA_vs PairDPReplay5_3abc.partA_v1 PairDPReplay5_3abc.part_v2_a PairDPReplay5_3abc.part_v2_b PairDPReplay5_3abc.part_v2_c)
private theorem step_18_4 : iterMidOpt 18 1 (unpackCkpt 18 ck18_3) = unpackCkpt 18 ck18_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_4abc.partA_vs PairDPReplay5_4abc.partA_v1 PairDPReplay5_4abc.part_v2_a PairDPReplay5_4abc.part_v2_b PairDPReplay5_4abc.part_v2_c)
private theorem step_18_5 : iterMidOpt 18 1 (unpackCkpt 18 ck18_4) = unpackCkpt 18 ck18_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_5abc.partA_vs PairDPReplay5_5abc.partA_v1 PairDPReplay5_5abc.part_v2_a PairDPReplay5_5abc.part_v2_b PairDPReplay5_5abc.part_v2_c)
private theorem step_18_6 : iterMidOpt 18 1 (unpackCkpt 18 ck18_5) = unpackCkpt 18 ck18_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_6abc.partA_vs PairDPReplay5_6abc.partA_v1 PairDPReplay5_6abc.part_v2_a PairDPReplay5_6abc.part_v2_b PairDPReplay5_6abc.part_v2_c)
private theorem step_18_7 : iterMidOpt 18 1 (unpackCkpt 18 ck18_6) = unpackCkpt 18 ck18_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_7abc.partA_vs PairDPReplay5_7abc.partA_v1 PairDPReplay5_7abc.part_v2_a PairDPReplay5_7abc.part_v2_b PairDPReplay5_7abc.part_v2_c)
private theorem step_18_8 : iterMidOpt 18 1 (unpackCkpt 18 ck18_7) = unpackCkpt 18 ck18_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_8abc.partA_vs PairDPReplay5_8abc.partA_v1 PairDPReplay5_8abc.part_v2_a PairDPReplay5_8abc.part_v2_b PairDPReplay5_8abc.part_v2_c)
private theorem step_18_9 : iterMidOpt 18 1 (unpackCkpt 18 ck18_8) = unpackCkpt 18 ck18_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_9abc.partA_vs PairDPReplay5_9abc.partA_v1 PairDPReplay5_9abc.part_v2_a PairDPReplay5_9abc.part_v2_b PairDPReplay5_9abc.part_v2_c)
private theorem step_18_10 : iterMidOpt 18 1 (unpackCkpt 18 ck18_9) = unpackCkpt 18 ck18_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_10abc.partA_vs PairDPReplay5_10abc.partA_v1 PairDPReplay5_10abc.part_v2_a PairDPReplay5_10abc.part_v2_b PairDPReplay5_10abc.part_v2_c)

theorem pairDPVal_18 : pairDPVal 18 = 3349928950043310388361108 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 1 + 9 by rfl, iterMidOpt_add, step_18_1]
  rw [show (9 : Nat) = 1 + 8 by rfl, iterMidOpt_add, step_18_2]
  rw [show (8 : Nat) = 1 + 7 by rfl, iterMidOpt_add, step_18_3]
  rw [show (7 : Nat) = 1 + 6 by rfl, iterMidOpt_add, step_18_4]
  rw [show (6 : Nat) = 1 + 5 by rfl, iterMidOpt_add, step_18_5]
  rw [show (5 : Nat) = 1 + 4 by rfl, iterMidOpt_add, step_18_6]
  rw [show (4 : Nat) = 1 + 3 by rfl, iterMidOpt_add, step_18_7]
  rw [show (3 : Nat) = 1 + 2 by rfl, iterMidOpt_add, step_18_8]
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, step_18_9]
  rw [step_18_10]
  exact PairDPReplay5_r.root_18

end ShrincsGolfCandidate.M167_2832.PairDPReplay5
