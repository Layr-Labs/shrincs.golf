import ShrincsGolfCandidate.M167_2832.PairDPReplayDataD
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay5_1abc
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataD
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkA : Bool :=
  let st := initPairStateFast 18
  let esL := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildEsLayersF st.vs 18
  let e1L := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF st.v1 18
  let e2L := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2 st.v2) 18
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepVsFast 18 esL e2L == ck18_1.vs) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV1UpFast 18 esL e2L == ck18_1.v1Up) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 18 e1L e2L 0 3 == ck18_1.v2Up.take 3)

theorem checkA_ok : checkA = true := by decide +kernel

private theorem partA_conj :
    stepVsOpt 18 (buildEsLayers (initPairStateFast 18).vs 18) (buildE2Layers (initPairStateFast 18).v2 18) = ck18_1.vs ∧
    stepV1UpOpt 18 (buildEsLayers (initPairStateFast 18).vs 18) (buildE2Layers (initPairStateFast 18).v2 18) = ck18_1.v1Up ∧
    stepV2SliceOpt 18 (buildE1Layers (initPairStateFast 18).v1 18) (buildE2Layers (initPairStateFast 18).v2 18) 0 3 = ck18_1.v2Up.take 3 := by
  have h := checkA_ok; unfold checkA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hes := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildEsLayersF_eq (initPairStateFast 18).vs 18
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_eq (initPairStateFast 18).v1 18
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_compat (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2_compat (initPairStateFast 18).v2) 18
  rw [hes, he1] at h
  refine ⟨?_, ?_, ?_⟩
  · exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepVsFast_eq he2).symm.trans h.1.1
  · exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV1UpFast_eq (by decide) he2).symm.trans h.1.2
  · exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq (by decide) he2 0 3 (by decide)).symm.trans h.2

theorem partA_vs : stepVsOpt 18 (buildEsLayers (initPairStateFast 18).vs 18) (buildE2Layers (initPairStateFast 18).v2 18) = ck18_1.vs := partA_conj.1
theorem partA_v1 : stepV1UpOpt 18 (buildEsLayers (initPairStateFast 18).vs 18) (buildE2Layers (initPairStateFast 18).v2 18) = ck18_1.v1Up := partA_conj.2.1
theorem part_v2_a : stepV2SliceOpt 18 (buildE1Layers (initPairStateFast 18).v1 18) (buildE2Layers (initPairStateFast 18).v2 18) 0 3 = ck18_1.v2Up.take 3 := partA_conj.2.2

def check_b : Bool :=
  let st := initPairStateFast 18
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 18 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF st.v1 12)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2 st.v2) 12) 3 3 == (ck18_1.v2Up.drop 3).take 3

theorem check_b_ok : check_b = true := by decide +kernel

theorem part_v2_b : stepV2SliceOpt 18 (buildE1Layers (initPairStateFast 18).v1 18) (buildE2Layers (initPairStateFast 18).v2 18) 3 3 = (ck18_1.v2Up.drop 3).take 3 := by
  have h := check_b_ok; unfold check_b at h; dsimp only at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (initPairStateFast 18).v1 12 18 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2_compat (initPairStateFast 18).v2) 12 18 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

def check_c : Bool :=
  let st := initPairStateFast 18
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 18 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF st.v1 6)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2 st.v2) 6) 6 4 == ck18_1.v2Up.drop 6

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 18 (buildE1Layers (initPairStateFast 18).v1 18) (buildE2Layers (initPairStateFast 18).v2 18) 6 4 = ck18_1.v2Up.drop 6 := by
  have h := check_c_ok; unfold check_c at h; dsimp only at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (initPairStateFast 18).v1 6 18 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.compactE2_compat (initPairStateFast 18).v2) 6 18 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay5_1abc
