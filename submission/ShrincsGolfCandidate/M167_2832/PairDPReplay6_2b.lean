import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_2b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkS : Bool :=
  let st := (unpackCkpt 19 ck19_1)
  stepV2SliceOpt 19 (buildE1Layers st.v1 19) (buildE2Layers st.v2 19) 4 2 == (ck19_2.v2Up.drop 4).take 2

theorem checkS_ok : checkS = true := by decide +kernel

theorem part_v2 : stepV2SliceOpt 19 (buildE1Layers (unpackCkpt 19 ck19_1).v1 19) (buildE2Layers (unpackCkpt 19 ck19_1).v2 19) 4 2 = (ck19_2.v2Up.drop 4).take 2 := by
  have h := checkS_ok; unfold checkS at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_2b
