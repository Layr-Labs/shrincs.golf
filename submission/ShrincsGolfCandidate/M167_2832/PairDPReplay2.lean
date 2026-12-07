import ShrincsGolfCandidate.M167_2832.PairDPReplay2_1ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_2ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_3ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_4ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_5ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_6ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_7ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_8ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_9ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_10ab
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay2
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB

private theorem step_15_1 : iterMidOpt 15 1 (initPairStateFast 15) = unpackCkpt 15 ck15_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_1ab.partA_vs PairDPReplay2_1ab.partA_v1 PairDPReplay2_1ab.part_v2_a PairDPReplay2_1ab.part_v2_b)
private theorem step_15_2 : iterMidOpt 15 1 (unpackCkpt 15 ck15_1) = unpackCkpt 15 ck15_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_2ab.partA_vs PairDPReplay2_2ab.partA_v1 PairDPReplay2_2ab.part_v2_a PairDPReplay2_2ab.part_v2_b)
private theorem step_15_3 : iterMidOpt 15 1 (unpackCkpt 15 ck15_2) = unpackCkpt 15 ck15_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_3ab.partA_vs PairDPReplay2_3ab.partA_v1 PairDPReplay2_3ab.part_v2_a PairDPReplay2_3ab.part_v2_b)
private theorem step_15_4 : iterMidOpt 15 1 (unpackCkpt 15 ck15_3) = unpackCkpt 15 ck15_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_4ab.partA_vs PairDPReplay2_4ab.partA_v1 PairDPReplay2_4ab.part_v2_a PairDPReplay2_4ab.part_v2_b)
private theorem step_15_5 : iterMidOpt 15 1 (unpackCkpt 15 ck15_4) = unpackCkpt 15 ck15_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_5ab.partA_vs PairDPReplay2_5ab.partA_v1 PairDPReplay2_5ab.part_v2_a PairDPReplay2_5ab.part_v2_b)
private theorem step_15_6 : iterMidOpt 15 1 (unpackCkpt 15 ck15_5) = unpackCkpt 15 ck15_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_6ab.partA_vs PairDPReplay2_6ab.partA_v1 PairDPReplay2_6ab.part_v2_a PairDPReplay2_6ab.part_v2_b)
private theorem step_15_7 : iterMidOpt 15 1 (unpackCkpt 15 ck15_6) = unpackCkpt 15 ck15_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_7ab.partA_vs PairDPReplay2_7ab.partA_v1 PairDPReplay2_7ab.part_v2_a PairDPReplay2_7ab.part_v2_b)
private theorem step_15_8 : iterMidOpt 15 1 (unpackCkpt 15 ck15_7) = unpackCkpt 15 ck15_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_8ab.partA_vs PairDPReplay2_8ab.partA_v1 PairDPReplay2_8ab.part_v2_a PairDPReplay2_8ab.part_v2_b)
private theorem step_15_9 : iterMidOpt 15 1 (unpackCkpt 15 ck15_8) = unpackCkpt 15 ck15_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_9ab.partA_vs PairDPReplay2_9ab.partA_v1 PairDPReplay2_9ab.part_v2_a PairDPReplay2_9ab.part_v2_b)
private theorem step_15_10 : iterMidOpt 15 1 (unpackCkpt 15 ck15_9) = unpackCkpt 15 ck15_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_10ab.partA_vs PairDPReplay2_10ab.partA_v1 PairDPReplay2_10ab.part_v2_a PairDPReplay2_10ab.part_v2_b)

theorem pairDPVal_15 : pairDPVal 15 = 529231004208069958212078 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 1 + 9 by rfl, iterMidOpt_add, step_15_1]
  rw [show (9 : Nat) = 1 + 8 by rfl, iterMidOpt_add, step_15_2]
  rw [show (8 : Nat) = 1 + 7 by rfl, iterMidOpt_add, step_15_3]
  rw [show (7 : Nat) = 1 + 6 by rfl, iterMidOpt_add, step_15_4]
  rw [show (6 : Nat) = 1 + 5 by rfl, iterMidOpt_add, step_15_5]
  rw [show (5 : Nat) = 1 + 4 by rfl, iterMidOpt_add, step_15_6]
  rw [show (4 : Nat) = 1 + 3 by rfl, iterMidOpt_add, step_15_7]
  rw [show (3 : Nat) = 1 + 2 by rfl, iterMidOpt_add, step_15_8]
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, step_15_9]
  rw [step_15_10]
  exact PairDPReplay2_r.root_15

end ShrincsGolfCandidate.M167_2832.PairDPReplay2
