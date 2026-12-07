import ShrincsGolfCandidate.M167_2832.PairDPReplay3_1a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_1b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_2a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_2b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_3a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_3b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_4a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_4b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_5a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_5b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_6a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_6b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_7a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_7b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_8a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_8b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_9a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_9b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_10b
import ShrincsGolfCandidate.M167_2832.PairDPReplay3_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay3
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB

private theorem step_16_1 : iterMidOpt 16 1 (initPairStateFast 16) = unpackCkpt 16 ck16_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_1a.partA_vs PairDPReplay3_1a.partA_v1 PairDPReplay3_1a.partA_v2a PairDPReplay3_1b.partB_v2b)
private theorem step_16_2 : iterMidOpt 16 1 (unpackCkpt 16 ck16_1) = unpackCkpt 16 ck16_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_2a.partA_vs PairDPReplay3_2a.partA_v1 PairDPReplay3_2a.partA_v2a PairDPReplay3_2b.partB_v2b)
private theorem step_16_3 : iterMidOpt 16 1 (unpackCkpt 16 ck16_2) = unpackCkpt 16 ck16_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_3a.partA_vs PairDPReplay3_3a.partA_v1 PairDPReplay3_3a.partA_v2a PairDPReplay3_3b.partB_v2b)
private theorem step_16_4 : iterMidOpt 16 1 (unpackCkpt 16 ck16_3) = unpackCkpt 16 ck16_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_4a.partA_vs PairDPReplay3_4a.partA_v1 PairDPReplay3_4a.partA_v2a PairDPReplay3_4b.partB_v2b)
private theorem step_16_5 : iterMidOpt 16 1 (unpackCkpt 16 ck16_4) = unpackCkpt 16 ck16_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_5a.partA_vs PairDPReplay3_5a.partA_v1 PairDPReplay3_5a.partA_v2a PairDPReplay3_5b.partB_v2b)
private theorem step_16_6 : iterMidOpt 16 1 (unpackCkpt 16 ck16_5) = unpackCkpt 16 ck16_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_6a.partA_vs PairDPReplay3_6a.partA_v1 PairDPReplay3_6a.partA_v2a PairDPReplay3_6b.partB_v2b)
private theorem step_16_7 : iterMidOpt 16 1 (unpackCkpt 16 ck16_6) = unpackCkpt 16 ck16_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_7a.partA_vs PairDPReplay3_7a.partA_v1 PairDPReplay3_7a.partA_v2a PairDPReplay3_7b.partB_v2b)
private theorem step_16_8 : iterMidOpt 16 1 (unpackCkpt 16 ck16_7) = unpackCkpt 16 ck16_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_8a.partA_vs PairDPReplay3_8a.partA_v1 PairDPReplay3_8a.partA_v2a PairDPReplay3_8b.partB_v2b)
private theorem step_16_9 : iterMidOpt 16 1 (unpackCkpt 16 ck16_8) = unpackCkpt 16 ck16_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_9a.partA_vs PairDPReplay3_9a.partA_v1 PairDPReplay3_9a.partA_v2a PairDPReplay3_9b.partB_v2b)
private theorem step_16_10 : iterMidOpt 16 1 (unpackCkpt 16 ck16_9) = unpackCkpt 16 ck16_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts (zMid := 5) (by decide) PairDPReplay3_10a.partA_vs PairDPReplay3_10a.partA_v1 PairDPReplay3_10a.partA_v2a PairDPReplay3_10b.partB_v2b)

theorem pairDPVal_16 : pairDPVal 16 = 1700570080226356780023239 := by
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
