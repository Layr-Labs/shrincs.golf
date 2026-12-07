import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay9_6c
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_c : Bool :=
  let st := (unpackCkpt 22 ck22_5)
  stepV2SliceOpt 22 (buildE1Layers st.v1 22) (buildE2Layers st.v2 22) 4 1 == (ck22_6.v2Up.drop 4).take 1

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 22 (buildE1Layers (unpackCkpt 22 ck22_5).v1 22) (buildE2Layers (unpackCkpt 22 ck22_5).v2 22) 4 1 = (ck22_6.v2Up.drop 4).take 1 := by
  have h := check_c_ok; unfold check_c at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay9_6c
