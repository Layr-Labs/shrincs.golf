import ShrincsGolfCandidate.M167_2832.PairDPReplayDataD
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay5_10b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataD
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkS : Bool :=
  let st := (unpackCkpt 18 ck18_9)
  stepV2SliceOpt 18 (buildE1Layers st.v1 18) (buildE2Layers st.v2 18) 3 3 == (ck18_10.v2Up.drop 3).take 3

theorem checkS_ok : checkS = true := by decide +kernel

theorem part_v2 : stepV2SliceOpt 18 (buildE1Layers (unpackCkpt 18 ck18_9).v1 18) (buildE2Layers (unpackCkpt 18 ck18_9).v2 18) 3 3 = (ck18_10.v2Up.drop 3).take 3 := by
  have h := checkS_ok; unfold checkS at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay5_10b
