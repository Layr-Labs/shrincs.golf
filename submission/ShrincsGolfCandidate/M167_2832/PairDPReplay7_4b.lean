import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay7_4b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkS : Bool :=
  let st := (unpackCkpt 20 ck20_3)
  stepV2SliceOpt 20 (buildE1Layers st.v1 20) (buildE2Layers st.v2 20) 4 1 == (ck20_4.v2Up.drop 4).take 1

theorem checkS_ok : checkS = true := by decide +kernel

theorem part_v2 : stepV2SliceOpt 20 (buildE1Layers (unpackCkpt 20 ck20_3).v1 20) (buildE2Layers (unpackCkpt 20 ck20_3).v2 20) 4 1 = (ck20_4.v2Up.drop 4).take 1 := by
  have h := checkS_ok; unfold checkS at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay7_4b
