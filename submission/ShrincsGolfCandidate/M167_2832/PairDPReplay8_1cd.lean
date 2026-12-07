import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_1cd
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_c : Bool :=
  let st := (initPairStateFast 21)
  stepV2SliceOpt 21 (buildE1Layers st.v1 21) (buildE2Layers st.v2 21) 4 1 == (ck21_1.v2Up.drop 4).take 1

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 21 (buildE1Layers (initPairStateFast 21).v1 21) (buildE2Layers (initPairStateFast 21).v2 21) 4 1 = (ck21_1.v2Up.drop 4).take 1 := by
  have h := check_c_ok; unfold check_c at h; dsimp only at h
  exact beq_iff_eq.mp h

def check_d : Bool :=
  let st := (initPairStateFast 21)
  stepV2SliceOpt 21 (buildE1Layers st.v1 21) (buildE2Layers st.v2 21) 5 1 == (ck21_1.v2Up.drop 5).take 1

theorem check_d_ok : check_d = true := by decide +kernel

theorem part_v2_d : stepV2SliceOpt 21 (buildE1Layers (initPairStateFast 21).v1 21) (buildE2Layers (initPairStateFast 21).v2 21) 5 1 = (ck21_1.v2Up.drop 5).take 1 := by
  have h := check_d_ok; unfold check_d at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_1cd
