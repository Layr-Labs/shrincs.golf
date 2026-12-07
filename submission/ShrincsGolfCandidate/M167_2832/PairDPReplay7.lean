import ShrincsGolfCandidate.M167_2832.PairDPReplay7_10
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_1a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_1b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_1c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_1d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_1e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_20
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_2a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_2b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_2c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_2d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_2e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_30
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_3a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_3b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_3c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_3d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_3e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_40
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_4a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_4b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_4c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_4d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_4e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_50
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_5a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_5b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_5c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_5d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_5e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_60
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_6a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_6b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_6c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_6d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_6e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_70
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_7a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_7b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_7c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_7d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_7e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_80
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_8a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_8b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_8c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_8d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_8e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_90
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_9a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_9b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_9c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_9d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_9e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_100
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_10a
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_10b
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_10c
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_10d
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_10e
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_ra
import ShrincsGolfCandidate.M167_2832.PairDPReplay7_rb
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay7
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2

private theorem step_20_1 : iterMidOpt 20 1 (initPairStateFast 20) = unpackCkpt 20 ck20_1 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_10.part0_vs PairDPReplay7_10.part0_v1 PairDPReplay7_1a.part_v2 PairDPReplay7_1b.part_v2 PairDPReplay7_1c.part_v2 PairDPReplay7_1d.part_v2 PairDPReplay7_1e.part_v2)
private theorem step_20_2 : iterMidOpt 20 1 (unpackCkpt 20 ck20_1) = unpackCkpt 20 ck20_2 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_20.part0_vs PairDPReplay7_20.part0_v1 PairDPReplay7_2a.part_v2 PairDPReplay7_2b.part_v2 PairDPReplay7_2c.part_v2 PairDPReplay7_2d.part_v2 PairDPReplay7_2e.part_v2)
private theorem step_20_3 : iterMidOpt 20 1 (unpackCkpt 20 ck20_2) = unpackCkpt 20 ck20_3 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_30.part0_vs PairDPReplay7_30.part0_v1 PairDPReplay7_3a.part_v2 PairDPReplay7_3b.part_v2 PairDPReplay7_3c.part_v2 PairDPReplay7_3d.part_v2 PairDPReplay7_3e.part_v2)
private theorem step_20_4 : iterMidOpt 20 1 (unpackCkpt 20 ck20_3) = unpackCkpt 20 ck20_4 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_40.part0_vs PairDPReplay7_40.part0_v1 PairDPReplay7_4a.part_v2 PairDPReplay7_4b.part_v2 PairDPReplay7_4c.part_v2 PairDPReplay7_4d.part_v2 PairDPReplay7_4e.part_v2)
private theorem step_20_5 : iterMidOpt 20 1 (unpackCkpt 20 ck20_4) = unpackCkpt 20 ck20_5 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_50.part0_vs PairDPReplay7_50.part0_v1 PairDPReplay7_5a.part_v2 PairDPReplay7_5b.part_v2 PairDPReplay7_5c.part_v2 PairDPReplay7_5d.part_v2 PairDPReplay7_5e.part_v2)
private theorem step_20_6 : iterMidOpt 20 1 (unpackCkpt 20 ck20_5) = unpackCkpt 20 ck20_6 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_60.part0_vs PairDPReplay7_60.part0_v1 PairDPReplay7_6a.part_v2 PairDPReplay7_6b.part_v2 PairDPReplay7_6c.part_v2 PairDPReplay7_6d.part_v2 PairDPReplay7_6e.part_v2)
private theorem step_20_7 : iterMidOpt 20 1 (unpackCkpt 20 ck20_6) = unpackCkpt 20 ck20_7 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_70.part0_vs PairDPReplay7_70.part0_v1 PairDPReplay7_7a.part_v2 PairDPReplay7_7b.part_v2 PairDPReplay7_7c.part_v2 PairDPReplay7_7d.part_v2 PairDPReplay7_7e.part_v2)
private theorem step_20_8 : iterMidOpt 20 1 (unpackCkpt 20 ck20_7) = unpackCkpt 20 ck20_8 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_80.part0_vs PairDPReplay7_80.part0_v1 PairDPReplay7_8a.part_v2 PairDPReplay7_8b.part_v2 PairDPReplay7_8c.part_v2 PairDPReplay7_8d.part_v2 PairDPReplay7_8e.part_v2)
private theorem step_20_9 : iterMidOpt 20 1 (unpackCkpt 20 ck20_8) = unpackCkpt 20 ck20_9 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_90.part0_vs PairDPReplay7_90.part0_v1 PairDPReplay7_9a.part_v2 PairDPReplay7_9b.part_v2 PairDPReplay7_9c.part_v2 PairDPReplay7_9d.part_v2 PairDPReplay7_9e.part_v2)
private theorem step_20_10 : iterMidOpt 20 1 (unpackCkpt 20 ck20_9) = unpackCkpt 20 ck20_10 :=
  stepPairOpt_of_ckpt (stepCkpt_of_parts5 (z1 := 4) (z2 := 5) (z3 := 7) (z4 := 9) (by decide) (by decide) (by decide) (by decide) PairDPReplay7_100.part0_vs PairDPReplay7_100.part0_v1 PairDPReplay7_10a.part_v2 PairDPReplay7_10b.part_v2 PairDPReplay7_10c.part_v2 PairDPReplay7_10d.part_v2 PairDPReplay7_10e.part_v2)

theorem pairDPVal_20 : pairDPVal 20 = 54844669882368559109188388 := by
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
