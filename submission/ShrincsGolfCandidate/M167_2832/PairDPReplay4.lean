import ShrincsGolfCandidate.M167_2832.PairDPReplay4_1abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_2abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_3abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_4abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_5abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_6abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_7abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_8abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_9abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_10abc
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay4
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataC

private theorem step_17_1 : iterMidOpt 17 1 (initPairStateFast 17) = unpackCkpt 17 ck17_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_1abc.partA_vs PairDPReplay4_1abc.partA_v1 PairDPReplay4_1abc.part_v2_a PairDPReplay4_1abc.part_v2_b PairDPReplay4_1abc.part_v2_c)
private theorem step_17_2 : iterMidOpt 17 1 (unpackCkpt 17 ck17_1) = unpackCkpt 17 ck17_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_2abc.partA_vs PairDPReplay4_2abc.partA_v1 PairDPReplay4_2abc.part_v2_a PairDPReplay4_2abc.part_v2_b PairDPReplay4_2abc.part_v2_c)
private theorem step_17_3 : iterMidOpt 17 1 (unpackCkpt 17 ck17_2) = unpackCkpt 17 ck17_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_3abc.partA_vs PairDPReplay4_3abc.partA_v1 PairDPReplay4_3abc.part_v2_a PairDPReplay4_3abc.part_v2_b PairDPReplay4_3abc.part_v2_c)
private theorem step_17_4 : iterMidOpt 17 1 (unpackCkpt 17 ck17_3) = unpackCkpt 17 ck17_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_4abc.partA_vs PairDPReplay4_4abc.partA_v1 PairDPReplay4_4abc.part_v2_a PairDPReplay4_4abc.part_v2_b PairDPReplay4_4abc.part_v2_c)
private theorem step_17_5 : iterMidOpt 17 1 (unpackCkpt 17 ck17_4) = unpackCkpt 17 ck17_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_5abc.partA_vs PairDPReplay4_5abc.partA_v1 PairDPReplay4_5abc.part_v2_a PairDPReplay4_5abc.part_v2_b PairDPReplay4_5abc.part_v2_c)
private theorem step_17_6 : iterMidOpt 17 1 (unpackCkpt 17 ck17_5) = unpackCkpt 17 ck17_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_6abc.partA_vs PairDPReplay4_6abc.partA_v1 PairDPReplay4_6abc.part_v2_a PairDPReplay4_6abc.part_v2_b PairDPReplay4_6abc.part_v2_c)
private theorem step_17_7 : iterMidOpt 17 1 (unpackCkpt 17 ck17_6) = unpackCkpt 17 ck17_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_7abc.partA_vs PairDPReplay4_7abc.partA_v1 PairDPReplay4_7abc.part_v2_a PairDPReplay4_7abc.part_v2_b PairDPReplay4_7abc.part_v2_c)
private theorem step_17_8 : iterMidOpt 17 1 (unpackCkpt 17 ck17_7) = unpackCkpt 17 ck17_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_8abc.partA_vs PairDPReplay4_8abc.partA_v1 PairDPReplay4_8abc.part_v2_a PairDPReplay4_8abc.part_v2_b PairDPReplay4_8abc.part_v2_c)
private theorem step_17_9 : iterMidOpt 17 1 (unpackCkpt 17 ck17_8) = unpackCkpt 17 ck17_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_9abc.partA_vs PairDPReplay4_9abc.partA_v1 PairDPReplay4_9abc.part_v2_a PairDPReplay4_9abc.part_v2_b PairDPReplay4_9abc.part_v2_c)
private theorem step_17_10 : iterMidOpt 17 1 (unpackCkpt 17 ck17_9) = unpackCkpt 17 ck17_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_10abc.partA_vs PairDPReplay4_10abc.partA_v1 PairDPReplay4_10abc.part_v2_a PairDPReplay4_10abc.part_v2_b PairDPReplay4_10abc.part_v2_c)

theorem pairDPVal_17 : pairDPVal 17 = 3339331042664149003408967 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 1 + 9 by rfl, iterMidOpt_add, step_17_1]
  rw [show (9 : Nat) = 1 + 8 by rfl, iterMidOpt_add, step_17_2]
  rw [show (8 : Nat) = 1 + 7 by rfl, iterMidOpt_add, step_17_3]
  rw [show (7 : Nat) = 1 + 6 by rfl, iterMidOpt_add, step_17_4]
  rw [show (6 : Nat) = 1 + 5 by rfl, iterMidOpt_add, step_17_5]
  rw [show (5 : Nat) = 1 + 4 by rfl, iterMidOpt_add, step_17_6]
  rw [show (4 : Nat) = 1 + 3 by rfl, iterMidOpt_add, step_17_7]
  rw [show (3 : Nat) = 1 + 2 by rfl, iterMidOpt_add, step_17_8]
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, step_17_9]
  rw [step_17_10]
  exact PairDPReplay4_r.root_17

end ShrincsGolfCandidate.M167_2832.PairDPReplay4
