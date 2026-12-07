import ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay2_10b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkS : Bool :=
  let st := (unpackCkpt 15 ck15_9)
  stepV2SliceOpt 15 (buildE1Layers st.v1 15) (buildE2Layers st.v2 15) 4 4 == ck15_10.v2Up.drop 4

theorem checkS_ok : checkS = true := by decide +kernel

theorem part_v2 : stepV2SliceOpt 15 (buildE1Layers (unpackCkpt 15 ck15_9).v1 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) 4 4 = ck15_10.v2Up.drop 4 := by
  have h := checkS_ok; unfold checkS at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay2_10b
