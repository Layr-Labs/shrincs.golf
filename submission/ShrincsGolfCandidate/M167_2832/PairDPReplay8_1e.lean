import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_1e
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkS : Bool :=
  let st := (initPairStateFast 21)
  stepV2SliceOpt 21 (buildE1Layers st.v1 21) (buildE2Layers st.v2 21) 7 2 == (ck21_1.v2Up.drop 7).take 2

theorem checkS_ok : checkS = true := by decide +kernel

theorem part_v2 : stepV2SliceOpt 21 (buildE1Layers (initPairStateFast 21).v1 21) (buildE2Layers (initPairStateFast 21).v2 21) 7 2 = (ck21_1.v2Up.drop 7).take 2 := by
  have h := checkS_ok; unfold checkS at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_1e
