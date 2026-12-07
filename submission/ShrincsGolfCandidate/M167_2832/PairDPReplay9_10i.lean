import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay9_10i
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_i : Bool :=
  let st := (unpackCkpt 22 ck22_9)
  stepV2SliceOpt 22 (buildE1Layers st.v1 22) (buildE2Layers st.v2 22) 10 2 == ck22_10.v2Up.drop 10

theorem check_i_ok : check_i = true := by decide +kernel

theorem part_v2_i : stepV2SliceOpt 22 (buildE1Layers (unpackCkpt 22 ck22_9).v1 22) (buildE2Layers (unpackCkpt 22 ck22_9).v2 22) 10 2 = ck22_10.v2Up.drop 10 := by
  have h := check_i_ok; unfold check_i at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay9_10i
