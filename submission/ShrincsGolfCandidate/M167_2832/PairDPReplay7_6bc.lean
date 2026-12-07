import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay7_6bc
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_b : Bool :=
  let st := (unpackCkpt 20 ck20_5)
  stepV2SliceOpt 20 (buildE1Layers st.v1 20) (buildE2Layers st.v2 20) 4 2 == (ck20_6.v2Up.drop 4).take 2

theorem check_b_ok : check_b = true := by decide +kernel

theorem part_v2_b : stepV2SliceOpt 20 (buildE1Layers (unpackCkpt 20 ck20_5).v1 20) (buildE2Layers (unpackCkpt 20 ck20_5).v2 20) 4 2 = (ck20_6.v2Up.drop 4).take 2 := by
  have h := check_b_ok; unfold check_b at h; dsimp only at h
  exact beq_iff_eq.mp h

def check_c : Bool :=
  let st := (unpackCkpt 20 ck20_5)
  stepV2SliceOpt 20 (buildE1Layers st.v1 20) (buildE2Layers st.v2 20) 6 1 == (ck20_6.v2Up.drop 6).take 1

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 20 (buildE1Layers (unpackCkpt 20 ck20_5).v1 20) (buildE2Layers (unpackCkpt 20 ck20_5).v2 20) 6 1 = (ck20_6.v2Up.drop 6).take 1 := by
  have h := check_c_ok; unfold check_c at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay7_6bc
