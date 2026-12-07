import ShrincsGolfCandidate.M167_2832.PairDPReplay7_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_1bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_1de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_20a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_2bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_2de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_30a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_3bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_3de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_40a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_4bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_4de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_50a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_5bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_5de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_60a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_6bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_6de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_70a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_7bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_7de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_80a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_8bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_8de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_90a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_9bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_9de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_100a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_10bc
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_10de
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_ra
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_rb
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay7
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2

private theorem step_20_1 : iterMidOpt 20 1 (initPairStateFast 20) = unpackCkpt 20 ck20_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_10a.part0_vs PairDPReplay7_10a.part0_v1 PairDPReplay7_10a.part_v2_a PairDPReplay7_1bc.part_v2_b PairDPReplay7_1bc.part_v2_c PairDPReplay7_1de.part_v2_d PairDPReplay7_1de.part_v2_e)
private theorem step_20_2 : iterMidOpt 20 1 (unpackCkpt 20 ck20_1) = unpackCkpt 20 ck20_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_20a.part0_vs PairDPReplay7_20a.part0_v1 PairDPReplay7_20a.part_v2_a PairDPReplay7_2bc.part_v2_b PairDPReplay7_2bc.part_v2_c PairDPReplay7_2de.part_v2_d PairDPReplay7_2de.part_v2_e)
private theorem step_20_3 : iterMidOpt 20 1 (unpackCkpt 20 ck20_2) = unpackCkpt 20 ck20_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_30a.part0_vs PairDPReplay7_30a.part0_v1 PairDPReplay7_30a.part_v2_a PairDPReplay7_3bc.part_v2_b PairDPReplay7_3bc.part_v2_c PairDPReplay7_3de.part_v2_d PairDPReplay7_3de.part_v2_e)
private theorem step_20_4 : iterMidOpt 20 1 (unpackCkpt 20 ck20_3) = unpackCkpt 20 ck20_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_40a.part0_vs PairDPReplay7_40a.part0_v1 PairDPReplay7_40a.part_v2_a PairDPReplay7_4bc.part_v2_b PairDPReplay7_4bc.part_v2_c PairDPReplay7_4de.part_v2_d PairDPReplay7_4de.part_v2_e)
private theorem step_20_5 : iterMidOpt 20 1 (unpackCkpt 20 ck20_4) = unpackCkpt 20 ck20_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_50a.part0_vs PairDPReplay7_50a.part0_v1 PairDPReplay7_50a.part_v2_a PairDPReplay7_5bc.part_v2_b PairDPReplay7_5bc.part_v2_c PairDPReplay7_5de.part_v2_d PairDPReplay7_5de.part_v2_e)
private theorem step_20_6 : iterMidOpt 20 1 (unpackCkpt 20 ck20_5) = unpackCkpt 20 ck20_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_60a.part0_vs PairDPReplay7_60a.part0_v1 PairDPReplay7_60a.part_v2_a PairDPReplay7_6bc.part_v2_b PairDPReplay7_6bc.part_v2_c PairDPReplay7_6de.part_v2_d PairDPReplay7_6de.part_v2_e)
private theorem step_20_7 : iterMidOpt 20 1 (unpackCkpt 20 ck20_6) = unpackCkpt 20 ck20_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_70a.part0_vs PairDPReplay7_70a.part0_v1 PairDPReplay7_70a.part_v2_a PairDPReplay7_7bc.part_v2_b PairDPReplay7_7bc.part_v2_c PairDPReplay7_7de.part_v2_d PairDPReplay7_7de.part_v2_e)
private theorem step_20_8 : iterMidOpt 20 1 (unpackCkpt 20 ck20_7) = unpackCkpt 20 ck20_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_80a.part0_vs PairDPReplay7_80a.part0_v1 PairDPReplay7_80a.part_v2_a PairDPReplay7_8bc.part_v2_b PairDPReplay7_8bc.part_v2_c PairDPReplay7_8de.part_v2_d PairDPReplay7_8de.part_v2_e)
private theorem step_20_9 : iterMidOpt 20 1 (unpackCkpt 20 ck20_8) = unpackCkpt 20 ck20_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_90a.part0_vs PairDPReplay7_90a.part0_v1 PairDPReplay7_90a.part_v2_a PairDPReplay7_9bc.part_v2_b PairDPReplay7_9bc.part_v2_c PairDPReplay7_9de.part_v2_d PairDPReplay7_9de.part_v2_e)
private theorem step_20_10 : iterMidOpt 20 1 (unpackCkpt 20 ck20_9) = unpackCkpt 20 ck20_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 6) (z3 := 7) (z4 := 8) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_100a.part0_vs PairDPReplay7_100a.part0_v1 PairDPReplay7_100a.part_v2_a PairDPReplay7_10bc.part_v2_b PairDPReplay7_10bc.part_v2_c PairDPReplay7_10de.part_v2_d PairDPReplay7_10de.part_v2_e)

theorem pairDPVal_20 : pairDPVal 20 = 17889691923359829140535212 := by
  refine (runPairOpt_eq (by decide)).symm.trans ?_
  unfold runPairOpt
  rw [show (10 : Nat) = 1 + 9 by rfl, iterMidOpt_add, step_20_1]
  rw [show (9 : Nat) = 1 + 8 by rfl, iterMidOpt_add, step_20_2]
  rw [show (8 : Nat) = 1 + 7 by rfl, iterMidOpt_add, step_20_3]
  rw [show (7 : Nat) = 1 + 6 by rfl, iterMidOpt_add, step_20_4]
  rw [show (6 : Nat) = 1 + 5 by rfl, iterMidOpt_add, step_20_5]
  rw [show (5 : Nat) = 1 + 4 by rfl, iterMidOpt_add, step_20_6]
  rw [show (4 : Nat) = 1 + 3 by rfl, iterMidOpt_add, step_20_7]
  rw [show (3 : Nat) = 1 + 2 by rfl, iterMidOpt_add, step_20_8]
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, step_20_9]
  rw [step_20_10]
  exact (step0AndRootOpt_of_parts2 (zMid := 6) (by decide)
    PairDPReplay7_ra.rootSame PairDPReplay7_ra.rootDiffA PairDPReplay7_rb.rootDiffB).trans (by decide)

end ShrincsGolfCandidate.M167_2832.PairDPReplay7
