import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_1cd
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_c : Bool :=
  let st := initPairStateFast 19
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 19 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF st.v1 7)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2 st.v2) 7) 6 1 == (ck19_1.v2Up.drop 6).take 1

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 19 (buildE1Layers (initPairStateFast 19).v1 19) (buildE2Layers (initPairStateFast 19).v2 19) 6 1 = (ck19_1.v2Up.drop 6).take 1 := by
  have h := check_c_ok; unfold check_c at h; dsimp only at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (initPairStateFast 19).v1 7 19 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2_compat (initPairStateFast 19).v2) 7 19 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

def check_d : Bool :=
  let st := initPairStateFast 19
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 19 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF st.v1 5)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2 st.v2) 5) 7 3 == ck19_1.v2Up.drop 7

theorem check_d_ok : check_d = true := by decide +kernel

theorem part_v2_d : stepV2SliceOpt 19 (buildE1Layers (initPairStateFast 19).v1 19) (buildE2Layers (initPairStateFast 19).v2 19) 7 3 = ck19_1.v2Up.drop 7 := by
  have h := check_d_ok; unfold check_d at h; dsimp only at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (initPairStateFast 19).v1 5 19 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2_compat (initPairStateFast 19).v2) 5 19 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_1cd
