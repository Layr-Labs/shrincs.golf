import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_1h
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_h : Bool :=
  let st := (initPairStateFast 21)
  stepV2SliceOpt 21 (buildE1Layers st.v1 21) (buildE2Layers st.v2 21) 9 2 == ck21_1.v2Up.drop 9

theorem check_h_ok : check_h = true := by decide +kernel

theorem part_v2_h : stepV2SliceOpt 21 (buildE1Layers (initPairStateFast 21).v1 21) (buildE2Layers (initPairStateFast 21).v2 21) 9 2 = ck21_1.v2Up.drop 9 := by
  have h := check_h_ok; unfold check_h at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_1h
