import ShrincsGolfCandidate.M167_2832.PairDPReplay3_1ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_2ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_3ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_4ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_5ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_6ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_7ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_8ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_9ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_10ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay3
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB

private theorem step_16_1 : iterMidOpt 16 1 (initPairStateFast 16) = unpackCkpt 16 ck16_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_1ab.partA_vs PairDPReplay3_1ab.partA_v1 PairDPReplay3_1ab.part_v2_a PairDPReplay3_1ab.part_v2_b)
private theorem step_16_2 : iterMidOpt 16 1 (unpackCkpt 16 ck16_1) = unpackCkpt 16 ck16_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_2ab.partA_vs PairDPReplay3_2ab.partA_v1 PairDPReplay3_2ab.part_v2_a PairDPReplay3_2ab.part_v2_b)
private theorem step_16_3 : iterMidOpt 16 1 (unpackCkpt 16 ck16_2) = unpackCkpt 16 ck16_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_3ab.partA_vs PairDPReplay3_3ab.partA_v1 PairDPReplay3_3ab.part_v2_a PairDPReplay3_3ab.part_v2_b)
private theorem step_16_4 : iterMidOpt 16 1 (unpackCkpt 16 ck16_3) = unpackCkpt 16 ck16_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_4ab.partA_vs PairDPReplay3_4ab.partA_v1 PairDPReplay3_4ab.part_v2_a PairDPReplay3_4ab.part_v2_b)
private theorem step_16_5 : iterMidOpt 16 1 (unpackCkpt 16 ck16_4) = unpackCkpt 16 ck16_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_5ab.partA_vs PairDPReplay3_5ab.partA_v1 PairDPReplay3_5ab.part_v2_a PairDPReplay3_5ab.part_v2_b)
private theorem step_16_6 : iterMidOpt 16 1 (unpackCkpt 16 ck16_5) = unpackCkpt 16 ck16_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_6ab.partA_vs PairDPReplay3_6ab.partA_v1 PairDPReplay3_6ab.part_v2_a PairDPReplay3_6ab.part_v2_b)
private theorem step_16_7 : iterMidOpt 16 1 (unpackCkpt 16 ck16_6) = unpackCkpt 16 ck16_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_7ab.partA_vs PairDPReplay3_7ab.partA_v1 PairDPReplay3_7ab.part_v2_a PairDPReplay3_7ab.part_v2_b)
private theorem step_16_8 : iterMidOpt 16 1 (unpackCkpt 16 ck16_7) = unpackCkpt 16 ck16_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_8ab.partA_vs PairDPReplay3_8ab.partA_v1 PairDPReplay3_8ab.part_v2_a PairDPReplay3_8ab.part_v2_b)
private theorem step_16_9 : iterMidOpt 16 1 (unpackCkpt 16 ck16_8) = unpackCkpt 16 ck16_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_9ab.partA_vs PairDPReplay3_9ab.partA_v1 PairDPReplay3_9ab.part_v2_a PairDPReplay3_9ab.part_v2_b)
private theorem step_16_10 : iterMidOpt 16 1 (unpackCkpt 16 ck16_9) = unpackCkpt 16 ck16_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay3_10ab.partA_vs PairDPReplay3_10ab.partA_v1 PairDPReplay3_10ab.part_v2_a PairDPReplay3_10ab.part_v2_b)

theorem pairDPVal_16 : pairDPVal 16 = 1352682582620886668286088 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 1 + 9 by rfl, iterMidOpt_add, step_16_1]
  rw [show (9 : Nat) = 1 + 8 by rfl, iterMidOpt_add, step_16_2]
  rw [show (8 : Nat) = 1 + 7 by rfl, iterMidOpt_add, step_16_3]
  rw [show (7 : Nat) = 1 + 6 by rfl, iterMidOpt_add, step_16_4]
  rw [show (6 : Nat) = 1 + 5 by rfl, iterMidOpt_add, step_16_5]
  rw [show (5 : Nat) = 1 + 4 by rfl, iterMidOpt_add, step_16_6]
  rw [show (4 : Nat) = 1 + 3 by rfl, iterMidOpt_add, step_16_7]
  rw [show (3 : Nat) = 1 + 2 by rfl, iterMidOpt_add, step_16_8]
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, step_16_9]
  rw [step_16_10]
  exact PairDPReplay3_r.root_16

end ShrincsGolfCandidate.M167_2832.PairDPReplay3
