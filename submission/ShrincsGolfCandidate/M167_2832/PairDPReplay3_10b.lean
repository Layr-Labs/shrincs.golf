import ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay3_10b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkB : Bool :=
  let st := (unpackCkpt 16 ck16_9)
  stepV2SliceOpt 16 (buildE1Layers st.v1 16) (buildE2Layers st.v2 16) 5 4 == ck16_10.v2Up.drop 5

theorem checkB_ok : checkB = true := by decide +kernel

theorem partB_v2b : stepV2SliceOpt 16 (buildE1Layers (unpackCkpt 16 ck16_9).v1 16) (buildE2Layers (unpackCkpt 16 ck16_9).v2 16) 5 4 = ck16_10.v2Up.drop 5 := by
  have h := checkB_ok; unfold checkB at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay3_10b
