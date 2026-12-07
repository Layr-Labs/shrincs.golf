import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_6cd
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_c : Bool :=
  let st := (unpackCkpt 21 ck21_5)
  stepV2SliceOpt 21 (buildE1Layers st.v1 21) (buildE2Layers st.v2 21) 4 1 == (ck21_6.v2Up.drop 4).take 1

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 21 (buildE1Layers (unpackCkpt 21 ck21_5).v1 21) (buildE2Layers (unpackCkpt 21 ck21_5).v2 21) 4 1 = (ck21_6.v2Up.drop 4).take 1 := by
  have h := check_c_ok; unfold check_c at h; dsimp only at h
  exact beq_iff_eq.mp h

def check_d : Bool :=
  let st := (unpackCkpt 21 ck21_5)
  stepV2SliceOpt 21 (buildE1Layers st.v1 21) (buildE2Layers st.v2 21) 5 1 == (ck21_6.v2Up.drop 5).take 1

theorem check_d_ok : check_d = true := by decide +kernel

theorem part_v2_d : stepV2SliceOpt 21 (buildE1Layers (unpackCkpt 21 ck21_5).v1 21) (buildE2Layers (unpackCkpt 21 ck21_5).v2 21) 5 1 = (ck21_6.v2Up.drop 5).take 1 := by
  have h := check_d_ok; unfold check_d at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_6cd
