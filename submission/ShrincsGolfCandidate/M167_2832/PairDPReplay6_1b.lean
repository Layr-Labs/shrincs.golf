import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_1b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_b : Bool :=
  let st := initPairStateFast 19
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 19 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF st.v1 11)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2 st.v2) 11) 4 2 == (ck19_1.v2Up.drop 4).take 2

theorem check_b_ok : check_b = true := by decide +kernel

theorem part_v2_b : stepV2SliceOpt 19 (buildE1Layers (initPairStateFast 19).v1 19) (buildE2Layers (initPairStateFast 19).v2 19) 4 2 = (ck19_1.v2Up.drop 4).take 2 := by
  have h := check_b_ok; unfold check_b at h; dsimp only at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (initPairStateFast 19).v1 11 19 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2_compat (initPairStateFast 19).v2) 11 19 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_1b
