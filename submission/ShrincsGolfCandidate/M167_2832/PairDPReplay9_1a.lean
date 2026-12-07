import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay9_1a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_a : Bool :=
  let st := (initPairStateFast 22)
  stepV2SliceOpt 22 (buildE1Layers st.v1 22) (buildE2Layers st.v2 22) 0 3 == ck22_1.v2Up.take 3

theorem check_a_ok : check_a = true := by decide +kernel

theorem part_v2_a : stepV2SliceOpt 22 (buildE1Layers (initPairStateFast 22).v1 22) (buildE2Layers (initPairStateFast 22).v2 22) 0 3 = ck22_1.v2Up.take 3 := by
  have h := check_a_ok; unfold check_a at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay9_1a
