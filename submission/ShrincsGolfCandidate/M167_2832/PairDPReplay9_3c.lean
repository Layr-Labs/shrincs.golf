import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay9_3c
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_c : Bool :=
  let st := (unpackCkpt 22 ck22_2)
  stepV2SliceOpt 22 (buildE1Layers st.v1 22) (buildE2Layers st.v2 22) 4 1 == (ck22_3.v2Up.drop 4).take 1

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 22 (buildE1Layers (unpackCkpt 22 ck22_2).v1 22) (buildE2Layers (unpackCkpt 22 ck22_2).v2 22) 4 1 = (ck22_3.v2Up.drop 4).take 1 := by
  have h := check_c_ok; unfold check_c at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay9_3c
