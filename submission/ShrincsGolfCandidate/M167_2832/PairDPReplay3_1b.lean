import ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay3_1b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkB : Bool :=
  let st := (initPairStateFast 16)
  stepV2SliceOpt 16 (buildE1Layers st.v1 16) (buildE2Layers st.v2 16) 5 4 == ck16_1.v2Up.drop 5

theorem checkB_ok : checkB = true := by decide +kernel

theorem partB_v2b : stepV2SliceOpt 16 (buildE1Layers (initPairStateFast 16).v1 16) (buildE2Layers (initPairStateFast 16).v2 16) 5 4 = ck16_1.v2Up.drop 5 := by
  have h := checkB_ok; unfold checkB at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay3_1b
