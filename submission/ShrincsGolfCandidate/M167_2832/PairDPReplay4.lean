import ShrincsGolfCandidate.M167_2832.PairDPReplay4_1a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_1b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_1c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_2a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_2b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_2c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_3a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_3b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_3c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_4a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_4b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_4c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_5a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_5b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_5c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_6a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_6b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_6c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_7a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_7b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_7c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_8a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_8b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_8c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_9a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_9b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_9c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_10b
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_10c
import ShrincsGolfCandidate.M167_2832.PairDPReplay4_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay4
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataC

private theorem step_17_1 : iterMidOpt 17 1 (initPairStateFast 17) = unpackCkpt 17 ck17_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_1a.partA_vs PairDPReplay4_1a.partA_v1 PairDPReplay4_1a.part_v2 PairDPReplay4_1b.part_v2 PairDPReplay4_1c.part_v2)
private theorem step_17_2 : iterMidOpt 17 1 (unpackCkpt 17 ck17_1) = unpackCkpt 17 ck17_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_2a.partA_vs PairDPReplay4_2a.partA_v1 PairDPReplay4_2a.part_v2 PairDPReplay4_2b.part_v2 PairDPReplay4_2c.part_v2)
private theorem step_17_3 : iterMidOpt 17 1 (unpackCkpt 17 ck17_2) = unpackCkpt 17 ck17_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_3a.partA_vs PairDPReplay4_3a.partA_v1 PairDPReplay4_3a.part_v2 PairDPReplay4_3b.part_v2 PairDPReplay4_3c.part_v2)
private theorem step_17_4 : iterMidOpt 17 1 (unpackCkpt 17 ck17_3) = unpackCkpt 17 ck17_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_4a.partA_vs PairDPReplay4_4a.partA_v1 PairDPReplay4_4a.part_v2 PairDPReplay4_4b.part_v2 PairDPReplay4_4c.part_v2)
private theorem step_17_5 : iterMidOpt 17 1 (unpackCkpt 17 ck17_4) = unpackCkpt 17 ck17_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_5a.partA_vs PairDPReplay4_5a.partA_v1 PairDPReplay4_5a.part_v2 PairDPReplay4_5b.part_v2 PairDPReplay4_5c.part_v2)
private theorem step_17_6 : iterMidOpt 17 1 (unpackCkpt 17 ck17_5) = unpackCkpt 17 ck17_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_6a.partA_vs PairDPReplay4_6a.partA_v1 PairDPReplay4_6a.part_v2 PairDPReplay4_6b.part_v2 PairDPReplay4_6c.part_v2)
private theorem step_17_7 : iterMidOpt 17 1 (unpackCkpt 17 ck17_6) = unpackCkpt 17 ck17_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_7a.partA_vs PairDPReplay4_7a.partA_v1 PairDPReplay4_7a.part_v2 PairDPReplay4_7b.part_v2 PairDPReplay4_7c.part_v2)
private theorem step_17_8 : iterMidOpt 17 1 (unpackCkpt 17 ck17_7) = unpackCkpt 17 ck17_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_8a.partA_vs PairDPReplay4_8a.partA_v1 PairDPReplay4_8a.part_v2 PairDPReplay4_8b.part_v2 PairDPReplay4_8c.part_v2)
private theorem step_17_9 : iterMidOpt 17 1 (unpackCkpt 17 ck17_8) = unpackCkpt 17 ck17_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_9a.partA_vs PairDPReplay4_9a.partA_v1 PairDPReplay4_9a.part_v2 PairDPReplay4_9b.part_v2 PairDPReplay4_9c.part_v2)
private theorem step_17_10 : iterMidOpt 17 1 (unpackCkpt 17 ck17_9) = unpackCkpt 17 ck17_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay4_10a.partA_vs PairDPReplay4_10a.partA_v1 PairDPReplay4_10a.part_v2 PairDPReplay4_10b.part_v2 PairDPReplay4_10c.part_v2)

theorem pairDPVal_17 : pairDPVal 17 = 4487832405560110559971300 := by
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
