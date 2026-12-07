import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay9_5h
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_h : Bool :=
  let st := (unpackCkpt 22 ck22_4)
  stepV2SliceOpt 22 (buildE1Layers st.v1 22) (buildE2Layers st.v2 22) 9 1 == (ck22_5.v2Up.drop 9).take 1

theorem check_h_ok : check_h = true := by decide +kernel

theorem part_v2_h : stepV2SliceOpt 22 (buildE1Layers (unpackCkpt 22 ck22_4).v1 22) (buildE2Layers (unpackCkpt 22 ck22_4).v2 22) 9 1 = (ck22_5.v2Up.drop 9).take 1 := by
  have h := check_h_ok; unfold check_h at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay9_5h
