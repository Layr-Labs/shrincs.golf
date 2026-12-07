import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay7_1d
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkS : Bool :=
  let st := (initPairStateFast 20)
  stepV2SliceOpt 20 (buildE1Layers st.v1 20) (buildE2Layers st.v2 20) 7 2 == (ck20_1.v2Up.drop 7).take 2

theorem checkS_ok : checkS = true := by decide +kernel

theorem part_v2 : stepV2SliceOpt 20 (buildE1Layers (initPairStateFast 20).v1 20) (buildE2Layers (initPairStateFast 20).v2 20) 7 2 = (ck20_1.v2Up.drop 7).take 2 := by
  have h := checkS_ok; unfold checkS at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay7_1d
