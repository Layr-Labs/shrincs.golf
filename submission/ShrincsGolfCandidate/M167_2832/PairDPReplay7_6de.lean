import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay7_6de
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_d : Bool :=
  let st := (unpackCkpt 20 ck20_5)
  stepV2SliceOpt 20 (buildE1Layers st.v1 20) (buildE2Layers st.v2 20) 7 1 == (ck20_6.v2Up.drop 7).take 1

theorem check_d_ok : check_d = true := by decide +kernel

theorem part_v2_d : stepV2SliceOpt 20 (buildE1Layers (unpackCkpt 20 ck20_5).v1 20) (buildE2Layers (unpackCkpt 20 ck20_5).v2 20) 7 1 = (ck20_6.v2Up.drop 7).take 1 := by
  have h := check_d_ok; unfold check_d at h; dsimp only at h
  exact beq_iff_eq.mp h

def check_e : Bool :=
  let st := (unpackCkpt 20 ck20_5)
  stepV2SliceOpt 20 (buildE1Layers st.v1 20) (buildE2Layers st.v2 20) 8 3 == ck20_6.v2Up.drop 8

theorem check_e_ok : check_e = true := by decide +kernel

theorem part_v2_e : stepV2SliceOpt 20 (buildE1Layers (unpackCkpt 20 ck20_5).v1 20) (buildE2Layers (unpackCkpt 20 ck20_5).v2 20) 8 3 = ck20_6.v2Up.drop 8 := by
  have h := check_e_ok; unfold check_e at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay7_6de
