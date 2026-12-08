import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_9b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkB : Bool :=
  let st := (unpackCkpt 19 ck19_8)
  stepV2SliceOpt 19 (buildE1Layers st.v1 19) (buildE2Layers st.v2 19) 4 3 == (ck19_9.v2Up.drop 4).take 3

theorem checkB_ok : checkB = true := by decide +kernel

theorem partB_v2b : stepV2SliceOpt 19 (buildE1Layers (unpackCkpt 19 ck19_8).v1 19) (buildE2Layers (unpackCkpt 19 ck19_8).v2 19) 4 3 = (ck19_9.v2Up.drop 4).take 3 := by
  have h := checkB_ok; unfold checkB at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_9b
