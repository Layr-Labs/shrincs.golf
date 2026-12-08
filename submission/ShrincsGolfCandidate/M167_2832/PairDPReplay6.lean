import ShrincsGolfCandidate.M167_2832.PairDPReplay6_1a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_1b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_1c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_2a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_2b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_2c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_3a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_3b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_3c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_4a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_4b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_4c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_5a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_5b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_5c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_6a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_6b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_6c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_7a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_7b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_7c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_8a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_8b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_8c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_9a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_9b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_9c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_10b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_10c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_r
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE

private theorem step_19_1 : iterMidOpt 19 1 (initPairStateFast 19) = unpackCkpt 19 ck19_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_1a.partA_vs PairDPReplay6_1a.partA_v1 PairDPReplay6_1a.partA_v2a PairDPReplay6_1b.partB_v2b PairDPReplay6_1c.partC_v2c)
private theorem step_19_2 : iterMidOpt 19 1 (unpackCkpt 19 ck19_1) = unpackCkpt 19 ck19_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_2a.partA_vs PairDPReplay6_2a.partA_v1 PairDPReplay6_2a.partA_v2a PairDPReplay6_2b.partB_v2b PairDPReplay6_2c.partC_v2c)
private theorem step_19_3 : iterMidOpt 19 1 (unpackCkpt 19 ck19_2) = unpackCkpt 19 ck19_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_3a.partA_vs PairDPReplay6_3a.partA_v1 PairDPReplay6_3a.partA_v2a PairDPReplay6_3b.partB_v2b PairDPReplay6_3c.partC_v2c)
private theorem step_19_4 : iterMidOpt 19 1 (unpackCkpt 19 ck19_3) = unpackCkpt 19 ck19_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_4a.partA_vs PairDPReplay6_4a.partA_v1 PairDPReplay6_4a.partA_v2a PairDPReplay6_4b.partB_v2b PairDPReplay6_4c.partC_v2c)
private theorem step_19_5 : iterMidOpt 19 1 (unpackCkpt 19 ck19_4) = unpackCkpt 19 ck19_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_5a.partA_vs PairDPReplay6_5a.partA_v1 PairDPReplay6_5a.partA_v2a PairDPReplay6_5b.partB_v2b PairDPReplay6_5c.partC_v2c)
private theorem step_19_6 : iterMidOpt 19 1 (unpackCkpt 19 ck19_5) = unpackCkpt 19 ck19_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_6a.partA_vs PairDPReplay6_6a.partA_v1 PairDPReplay6_6a.partA_v2a PairDPReplay6_6b.partB_v2b PairDPReplay6_6c.partC_v2c)
private theorem step_19_7 : iterMidOpt 19 1 (unpackCkpt 19 ck19_6) = unpackCkpt 19 ck19_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_7a.partA_vs PairDPReplay6_7a.partA_v1 PairDPReplay6_7a.partA_v2a PairDPReplay6_7b.partB_v2b PairDPReplay6_7c.partC_v2c)
private theorem step_19_8 : iterMidOpt 19 1 (unpackCkpt 19 ck19_7) = unpackCkpt 19 ck19_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_8a.partA_vs PairDPReplay6_8a.partA_v1 PairDPReplay6_8a.partA_v2a PairDPReplay6_8b.partB_v2b PairDPReplay6_8c.partC_v2c)
private theorem step_19_9 : iterMidOpt 19 1 (unpackCkpt 19 ck19_8) = unpackCkpt 19 ck19_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_9a.partA_vs PairDPReplay6_9a.partA_v1 PairDPReplay6_9a.partA_v2a PairDPReplay6_9b.partB_v2b PairDPReplay6_9c.partC_v2c)
private theorem step_19_10 : iterMidOpt 19 1 (unpackCkpt 19 ck19_9) = unpackCkpt 19 ck19_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1Mid := 4) (z2Mid := 7) (by decide) (by decide) PairDPReplay6_10a.partA_vs PairDPReplay6_10a.partA_v1 PairDPReplay6_10a.partA_v2a PairDPReplay6_10b.partB_v2b PairDPReplay6_10c.partC_v2c)

theorem pairDPVal_19 : pairDPVal 19 = 12195354468695889283701890 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 1 + 9 by rfl, iterMidOpt_add, step_19_1]
  rw [show (9 : Nat) = 1 + 8 by rfl, iterMidOpt_add, step_19_2]
  rw [show (8 : Nat) = 1 + 7 by rfl, iterMidOpt_add, step_19_3]
  rw [show (7 : Nat) = 1 + 6 by rfl, iterMidOpt_add, step_19_4]
  rw [show (6 : Nat) = 1 + 5 by rfl, iterMidOpt_add, step_19_5]
  rw [show (5 : Nat) = 1 + 4 by rfl, iterMidOpt_add, step_19_6]
  rw [show (4 : Nat) = 1 + 3 by rfl, iterMidOpt_add, step_19_7]
  rw [show (3 : Nat) = 1 + 2 by rfl, iterMidOpt_add, step_19_8]
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, step_19_9]
  rw [step_19_10]
  exact PairDPReplay6_r.root_19

end ShrincsGolfCandidate.M167_2832.PairDPReplay6
