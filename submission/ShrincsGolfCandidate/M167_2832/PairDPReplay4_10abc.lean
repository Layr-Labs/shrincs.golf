import ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay4_10abc
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkA : Bool :=
  let esL := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildEsLayersF ck17_9.vs 17
  let e1L := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF (symmV1 17 ck17_9.v1Up) 17
  let e2L := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact 17 ck17_9.v2Up) 17
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepVsFast 17 esL e2L == ck17_10.vs) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV1UpFast 17 esL e2L == ck17_10.v1Up) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 17 e1L e2L 0 3 == ck17_10.v2Up.take 3)

theorem checkA_ok : checkA = true := by decide +kernel

private theorem partA_conj :
    stepVsOpt 17 (buildEsLayers (unpackCkpt 17 ck17_9).vs 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) = ck17_10.vs ∧
    stepV1UpOpt 17 (buildEsLayers (unpackCkpt 17 ck17_9).vs 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) = ck17_10.v1Up ∧
    stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_9).v1 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) 0 3 = ck17_10.v2Up.take 3 := by
  have h := checkA_ok; unfold checkA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hes := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildEsLayersF_eq ck17_9.vs 17
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_eq (symmV1 17 ck17_9.v1Up) 17
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_compat (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact_compat 17 ck17_9.v2Up) 17
  rw [hes, he1] at h
  refine ⟨?_, ?_, ?_⟩
  · exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepVsFast_eq he2).symm.trans h.1.1
  · exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV1UpFast_eq (by decide) he2).symm.trans h.1.2
  · exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq (by decide) he2 0 3 (by decide)).symm.trans h.2

theorem partA_vs : stepVsOpt 17 (buildEsLayers (unpackCkpt 17 ck17_9).vs 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) = ck17_10.vs := partA_conj.1
theorem partA_v1 : stepV1UpOpt 17 (buildEsLayers (unpackCkpt 17 ck17_9).vs 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) = ck17_10.v1Up := partA_conj.2.1
theorem part_v2_a : stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_9).v1 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) 0 3 = ck17_10.v2Up.take 3 := partA_conj.2.2

def check_b : Bool :=
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 17 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF (symmV1 17 ck17_9.v1Up) 11)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact 17 ck17_9.v2Up) 11) 3 3 == (ck17_10.v2Up.drop 3).take 3

theorem check_b_ok : check_b = true := by decide +kernel

theorem part_v2_b : stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_9).v1 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) 3 3 = (ck17_10.v2Up.drop 3).take 3 := by
  have h := check_b_ok; unfold check_b at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (symmV1 17 ck17_9.v1Up) 11 17 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact_compat 17 ck17_9.v2Up) 11 17 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

def check_c : Bool :=
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 17 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF (symmV1 17 ck17_9.v1Up) 5)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact 17 ck17_9.v2Up) 5) 6 3 == ck17_10.v2Up.drop 6

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_9).v1 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) 6 3 = ck17_10.v2Up.drop 6 := by
  have h := check_c_ok; unfold check_c at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (symmV1 17 ck17_9.v1Up) 5 17 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact_compat 17 ck17_9.v2Up) 5 17 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay4_10abc
