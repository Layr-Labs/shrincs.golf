import ShrincsGolfCandidate.M167_2832.PairDPReplayDataD
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay5_10c
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataD
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkC : Bool :=
  let st := (unpackCkpt 18 ck18_9)
  stepV2SliceOpt 18 (buildE1Layers st.v1 18) (buildE2Layers st.v2 18) 7 3 == ck18_10.v2Up.drop 7

theorem checkC_ok : checkC = true := by decide +kernel

theorem partC_v2c : stepV2SliceOpt 18 (buildE1Layers (unpackCkpt 18 ck18_9).v1 18) (buildE2Layers (unpackCkpt 18 ck18_9).v2 18) 7 3 = ck18_10.v2Up.drop 7 := by
  have h := checkC_ok; unfold checkC at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay5_10c
