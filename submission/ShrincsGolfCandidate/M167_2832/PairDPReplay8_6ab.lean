import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_6ab
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_a : Bool :=
  let st := (unpackCkpt 21 ck21_5)
  stepV2SliceOpt 21 (buildE1Layers st.v1 21) (buildE2Layers st.v2 21) 0 3 == ck21_6.v2Up.take 3

theorem check_a_ok : check_a = true := by decide +kernel

theorem part_v2_a : stepV2SliceOpt 21 (buildE1Layers (unpackCkpt 21 ck21_5).v1 21) (buildE2Layers (unpackCkpt 21 ck21_5).v2 21) 0 3 = ck21_6.v2Up.take 3 := by
  have h := check_a_ok; unfold check_a at h; dsimp only at h
  exact beq_iff_eq.mp h

def check_b : Bool :=
  let st := (unpackCkpt 21 ck21_5)
  stepV2SliceOpt 21 (buildE1Layers st.v1 21) (buildE2Layers st.v2 21) 3 1 == (ck21_6.v2Up.drop 3).take 1

theorem check_b_ok : check_b = true := by decide +kernel

theorem part_v2_b : stepV2SliceOpt 21 (buildE1Layers (unpackCkpt 21 ck21_5).v1 21) (buildE2Layers (unpackCkpt 21 ck21_5).v2 21) 3 1 = (ck21_6.v2Up.drop 3).take 1 := by
  have h := check_b_ok; unfold check_b at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_6ab
