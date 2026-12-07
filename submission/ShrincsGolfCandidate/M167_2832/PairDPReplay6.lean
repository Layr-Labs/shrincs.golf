import ShrincsGolfCandidate.M167_2832.PairDPReplay6_10
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_1a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_1b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_1c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_20
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_2a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_2b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_2c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_30
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_3a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_3b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_3c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_40
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_4a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_4b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_4c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_50
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_5a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_5b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_5c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_60
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_6a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_6b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_6c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_70
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_7a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_7b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_7c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_80
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_8a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_8b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_8c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_90
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_9a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_9b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_9c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_100
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_10b
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_10c
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_ra
import ShrincsGolfCandidate.M167_2832.PairDPReplay6_rb
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE

private theorem step_19_1 : iterMidOpt 19 1 (initPairStateFast 19) = unpackCkpt 19 ck19_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_10.part0_vs PairDPReplay6_10.part0_v1 PairDPReplay6_1a.part_v2 PairDPReplay6_1b.part_v2 PairDPReplay6_1c.part_v2)
private theorem step_19_2 : iterMidOpt 19 1 (unpackCkpt 19 ck19_1) = unpackCkpt 19 ck19_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_20.part0_vs PairDPReplay6_20.part0_v1 PairDPReplay6_2a.part_v2 PairDPReplay6_2b.part_v2 PairDPReplay6_2c.part_v2)
private theorem step_19_3 : iterMidOpt 19 1 (unpackCkpt 19 ck19_2) = unpackCkpt 19 ck19_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_30.part0_vs PairDPReplay6_30.part0_v1 PairDPReplay6_3a.part_v2 PairDPReplay6_3b.part_v2 PairDPReplay6_3c.part_v2)
private theorem step_19_4 : iterMidOpt 19 1 (unpackCkpt 19 ck19_3) = unpackCkpt 19 ck19_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_40.part0_vs PairDPReplay6_40.part0_v1 PairDPReplay6_4a.part_v2 PairDPReplay6_4b.part_v2 PairDPReplay6_4c.part_v2)
private theorem step_19_5 : iterMidOpt 19 1 (unpackCkpt 19 ck19_4) = unpackCkpt 19 ck19_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_50.part0_vs PairDPReplay6_50.part0_v1 PairDPReplay6_5a.part_v2 PairDPReplay6_5b.part_v2 PairDPReplay6_5c.part_v2)
private theorem step_19_6 : iterMidOpt 19 1 (unpackCkpt 19 ck19_5) = unpackCkpt 19 ck19_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_60.part0_vs PairDPReplay6_60.part0_v1 PairDPReplay6_6a.part_v2 PairDPReplay6_6b.part_v2 PairDPReplay6_6c.part_v2)
private theorem step_19_7 : iterMidOpt 19 1 (unpackCkpt 19 ck19_6) = unpackCkpt 19 ck19_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_70.part0_vs PairDPReplay6_70.part0_v1 PairDPReplay6_7a.part_v2 PairDPReplay6_7b.part_v2 PairDPReplay6_7c.part_v2)
private theorem step_19_8 : iterMidOpt 19 1 (unpackCkpt 19 ck19_7) = unpackCkpt 19 ck19_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_80.part0_vs PairDPReplay6_80.part0_v1 PairDPReplay6_8a.part_v2 PairDPReplay6_8b.part_v2 PairDPReplay6_8c.part_v2)
private theorem step_19_9 : iterMidOpt 19 1 (unpackCkpt 19 ck19_8) = unpackCkpt 19 ck19_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_90.part0_vs PairDPReplay6_90.part0_v1 PairDPReplay6_9a.part_v2 PairDPReplay6_9b.part_v2 PairDPReplay6_9c.part_v2)
private theorem step_19_10 : iterMidOpt 19 1 (unpackCkpt 19 ck19_9) = unpackCkpt 19 ck19_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts3 (z1 := 4) (z2 := 6) (by decide) (by decide) PairDPReplay6_100.part0_vs PairDPReplay6_100.part0_v1 PairDPReplay6_10a.part_v2 PairDPReplay6_10b.part_v2 PairDPReplay6_10c.part_v2)

theorem pairDPVal_19 : pairDPVal 19 = 24458607864470076859325367 := by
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
  exact (step0AndRootOpt_of_parts2 (zMid := 6) (by decide)
    PairDPReplay6_ra.rootSame PairDPReplay6_ra.rootDiffA PairDPReplay6_rb.rootDiffB).trans (by decide)

end ShrincsGolfCandidate.M167_2832.PairDPReplay6
