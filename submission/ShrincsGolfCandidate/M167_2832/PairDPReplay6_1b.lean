import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_1b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_b : Bool :=
  let st := (initPairStateFast 19)
  stepV2SliceOpt 19 (buildE1Layers st.v1 19) (buildE2Layers st.v2 19) 4 2 == (ck19_1.v2Up.drop 4).take 2

theorem check_b_ok : check_b = true := by decide +kernel

theorem part_v2_b : stepV2SliceOpt 19 (buildE1Layers (initPairStateFast 19).v1 19) (buildE2Layers (initPairStateFast 19).v2 19) 4 2 = (ck19_1.v2Up.drop 4).take 2 := by
  have h := check_b_ok; unfold check_b at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_1b
