import ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay2_10ab
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkA : Bool :=
  let esL := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildEsLayersF ck15_9.vs 15
  let e1L := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF (symmV1 15 ck15_9.v1Up) 15
  let e2L := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact 15 ck15_9.v2Up) 15
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepVsFast 15 esL e2L == ck15_10.vs) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV1UpFast 15 esL e2L == ck15_10.v1Up) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 15 e1L e2L 0 4 == ck15_10.v2Up.take 4)

theorem checkA_ok : checkA = true := by decide +kernel

private theorem partA_conj :
    stepVsOpt 15 (buildEsLayers (unpackCkpt 15 ck15_9).vs 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) = ck15_10.vs ∧
    stepV1UpOpt 15 (buildEsLayers (unpackCkpt 15 ck15_9).vs 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) = ck15_10.v1Up ∧
    stepV2SliceOpt 15 (buildE1Layers (unpackCkpt 15 ck15_9).v1 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) 0 4 = ck15_10.v2Up.take 4 := by
  have h := checkA_ok; unfold checkA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hes := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildEsLayersF_eq ck15_9.vs 15
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_eq (symmV1 15 ck15_9.v1Up) 15
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_compat (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact_compat 15 ck15_9.v2Up) 15
  rw [hes, he1] at h
  refine ⟨?_, ?_, ?_⟩
  · exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepVsFast_eq he2).symm.trans h.1.1
  · exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV1UpFast_eq (by decide) he2).symm.trans h.1.2
  · exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq (by decide) he2 0 4 (by decide)).symm.trans h.2

theorem partA_vs : stepVsOpt 15 (buildEsLayers (unpackCkpt 15 ck15_9).vs 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) = ck15_10.vs := partA_conj.1
theorem partA_v1 : stepV1UpOpt 15 (buildEsLayers (unpackCkpt 15 ck15_9).vs 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) = ck15_10.v1Up := partA_conj.2.1
theorem part_v2_a : stepV2SliceOpt 15 (buildE1Layers (unpackCkpt 15 ck15_9).v1 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) 0 4 = ck15_10.v2Up.take 4 := partA_conj.2.2

def check_b : Bool :=
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 15 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF (symmV1 15 ck15_9.v1Up) 7)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact 15 ck15_9.v2Up) 7) 4 4 == ck15_10.v2Up.drop 4

theorem check_b_ok : check_b = true := by decide +kernel

theorem part_v2_b : stepV2SliceOpt 15 (buildE1Layers (unpackCkpt 15 ck15_9).v1 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) 4 4 = ck15_10.v2Up.drop 4 := by
  have h := check_b_ok; unfold check_b at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (symmV1 15 ck15_9.v1Up) 7 15 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact_compat 15 ck15_9.v2Up) 7 15 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay2_10ab
