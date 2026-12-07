import ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay4_10b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkS : Bool :=
  let st := (unpackCkpt 17 ck17_9)
  stepV2SliceOpt 17 (buildE1Layers st.v1 17) (buildE2Layers st.v2 17) 3 3 == (ck17_10.v2Up.drop 3).take 3

theorem checkS_ok : checkS = true := by decide +kernel

theorem part_v2 : stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_9).v1 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) 3 3 = (ck17_10.v2Up.drop 3).take 3 := by
  have h := checkS_ok; unfold checkS at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay4_10b
