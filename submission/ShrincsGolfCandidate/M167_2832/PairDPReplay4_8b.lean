import ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay4_8b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkB : Bool :=
  let st := (unpackCkpt 17 ck17_7)
  stepV2SliceOpt 17 (buildE1Layers st.v1 17) (buildE2Layers st.v2 17) 5 4 == ck17_8.v2Up.drop 5

theorem checkB_ok : checkB = true := by decide +kernel

theorem partB_v2b : stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_7).v1 17) (buildE2Layers (unpackCkpt 17 ck17_7).v2 17) 5 4 = ck17_8.v2Up.drop 5 := by
  have h := checkB_ok; unfold checkB at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay4_8b
