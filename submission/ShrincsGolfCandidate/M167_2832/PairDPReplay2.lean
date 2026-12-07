import ShrincsGolfCandidate.M167_2832.PairDPReplay2_1a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_1b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_2a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_2b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_3a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_3b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_4a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_4b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_5a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_5b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_6a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_6b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_7a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_7b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_8a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_8b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_9a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_9b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_10b
import ShrincsGolfCandidate.M167_2832.PairDPReplay2_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay2
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB

private theorem step_15_1 : iterMidOpt 15 1 (initPairStateFast 15) = unpackCkpt 15 ck15_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_1a.partA_vs PairDPReplay2_1a.partA_v1 PairDPReplay2_1a.part_v2 PairDPReplay2_1b.part_v2)
private theorem step_15_2 : iterMidOpt 15 1 (unpackCkpt 15 ck15_1) = unpackCkpt 15 ck15_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_2a.partA_vs PairDPReplay2_2a.partA_v1 PairDPReplay2_2a.part_v2 PairDPReplay2_2b.part_v2)
private theorem step_15_3 : iterMidOpt 15 1 (unpackCkpt 15 ck15_2) = unpackCkpt 15 ck15_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_3a.partA_vs PairDPReplay2_3a.partA_v1 PairDPReplay2_3a.part_v2 PairDPReplay2_3b.part_v2)
private theorem step_15_4 : iterMidOpt 15 1 (unpackCkpt 15 ck15_3) = unpackCkpt 15 ck15_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_4a.partA_vs PairDPReplay2_4a.partA_v1 PairDPReplay2_4a.part_v2 PairDPReplay2_4b.part_v2)
private theorem step_15_5 : iterMidOpt 15 1 (unpackCkpt 15 ck15_4) = unpackCkpt 15 ck15_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_5a.partA_vs PairDPReplay2_5a.partA_v1 PairDPReplay2_5a.part_v2 PairDPReplay2_5b.part_v2)
private theorem step_15_6 : iterMidOpt 15 1 (unpackCkpt 15 ck15_5) = unpackCkpt 15 ck15_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_6a.partA_vs PairDPReplay2_6a.partA_v1 PairDPReplay2_6a.part_v2 PairDPReplay2_6b.part_v2)
private theorem step_15_7 : iterMidOpt 15 1 (unpackCkpt 15 ck15_6) = unpackCkpt 15 ck15_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_7a.partA_vs PairDPReplay2_7a.partA_v1 PairDPReplay2_7a.part_v2 PairDPReplay2_7b.part_v2)
private theorem step_15_8 : iterMidOpt 15 1 (unpackCkpt 15 ck15_7) = unpackCkpt 15 ck15_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_8a.partA_vs PairDPReplay2_8a.partA_v1 PairDPReplay2_8a.part_v2 PairDPReplay2_8b.part_v2)
private theorem step_15_9 : iterMidOpt 15 1 (unpackCkpt 15 ck15_8) = unpackCkpt 15 ck15_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_9a.partA_vs PairDPReplay2_9a.partA_v1 PairDPReplay2_9a.part_v2 PairDPReplay2_9b.part_v2)
private theorem step_15_10 : iterMidOpt 15 1 (unpackCkpt 15 ck15_9) = unpackCkpt 15 ck15_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 4) (by decide) PairDPReplay2_10a.partA_vs PairDPReplay2_10a.partA_v1 PairDPReplay2_10a.part_v2 PairDPReplay2_10b.part_v2)

theorem pairDPVal_15 : pairDPVal 15 = 724853536739404739629099 := by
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
