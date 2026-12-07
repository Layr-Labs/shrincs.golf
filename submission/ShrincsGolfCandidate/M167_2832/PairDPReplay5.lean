import ShrincsGolfCandidate.M167_2832.PairDPReplay5_1a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_1b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_1c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_2a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_2b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_2c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_3a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_3b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_3c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_4a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_4b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_4c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_5a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_5b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_5c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_6a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_6b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_6c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_7a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_7b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_7c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_8a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_8b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_8c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_9a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_9b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_9c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_10b
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_10c
import ShrincsGolfCandidate.M167_2832.PairDPReplay5_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay5
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataD

private theorem step_18_1 : iterMidOpt 18 1 (initPairStateFast 18) = unpackCkpt 18 ck18_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_1a.partA_vs PairDPReplay5_1a.partA_v1 PairDPReplay5_1a.part_v2 PairDPReplay5_1b.part_v2 PairDPReplay5_1c.part_v2)
private theorem step_18_2 : iterMidOpt 18 1 (unpackCkpt 18 ck18_1) = unpackCkpt 18 ck18_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_2a.partA_vs PairDPReplay5_2a.partA_v1 PairDPReplay5_2a.part_v2 PairDPReplay5_2b.part_v2 PairDPReplay5_2c.part_v2)
private theorem step_18_3 : iterMidOpt 18 1 (unpackCkpt 18 ck18_2) = unpackCkpt 18 ck18_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_3a.partA_vs PairDPReplay5_3a.partA_v1 PairDPReplay5_3a.part_v2 PairDPReplay5_3b.part_v2 PairDPReplay5_3c.part_v2)
private theorem step_18_4 : iterMidOpt 18 1 (unpackCkpt 18 ck18_3) = unpackCkpt 18 ck18_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_4a.partA_vs PairDPReplay5_4a.partA_v1 PairDPReplay5_4a.part_v2 PairDPReplay5_4b.part_v2 PairDPReplay5_4c.part_v2)
private theorem step_18_5 : iterMidOpt 18 1 (unpackCkpt 18 ck18_4) = unpackCkpt 18 ck18_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_5a.partA_vs PairDPReplay5_5a.partA_v1 PairDPReplay5_5a.part_v2 PairDPReplay5_5b.part_v2 PairDPReplay5_5c.part_v2)
private theorem step_18_6 : iterMidOpt 18 1 (unpackCkpt 18 ck18_5) = unpackCkpt 18 ck18_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_6a.partA_vs PairDPReplay5_6a.partA_v1 PairDPReplay5_6a.part_v2 PairDPReplay5_6b.part_v2 PairDPReplay5_6c.part_v2)
private theorem step_18_7 : iterMidOpt 18 1 (unpackCkpt 18 ck18_6) = unpackCkpt 18 ck18_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_7a.partA_vs PairDPReplay5_7a.partA_v1 PairDPReplay5_7a.part_v2 PairDPReplay5_7b.part_v2 PairDPReplay5_7c.part_v2)
private theorem step_18_8 : iterMidOpt 18 1 (unpackCkpt 18 ck18_7) = unpackCkpt 18 ck18_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_8a.partA_vs PairDPReplay5_8a.partA_v1 PairDPReplay5_8a.part_v2 PairDPReplay5_8b.part_v2 PairDPReplay5_8c.part_v2)
private theorem step_18_9 : iterMidOpt 18 1 (unpackCkpt 18 ck18_8) = unpackCkpt 18 ck18_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_9a.partA_vs PairDPReplay5_9a.partA_v1 PairDPReplay5_9a.part_v2 PairDPReplay5_9b.part_v2 PairDPReplay5_9c.part_v2)
private theorem step_18_10 : iterMidOpt 18 1 (unpackCkpt 18 ck18_9) = unpackCkpt 18 ck18_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 3) (z2 := 6) (by decide) (by decide) PairDPReplay5_10a.partA_vs PairDPReplay5_10a.partA_v1 PairDPReplay5_10a.part_v2 PairDPReplay5_10b.part_v2 PairDPReplay5_10c.part_v2)

theorem pairDPVal_18 : pairDPVal 18 = 10628143524489592711930189 := by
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
