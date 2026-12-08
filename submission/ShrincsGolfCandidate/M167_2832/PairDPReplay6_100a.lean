import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_100a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check0 : Bool :=
  let esL := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildEsLayersF ck19_9.vs 19
  let e2L := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact 19 ck19_9.v2Up) 19
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepVsFast 19 esL e2L == ck19_10.vs) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV1UpFast 19 esL e2L == ck19_10.v1Up)

theorem check0_ok : check0 = true := by decide +kernel

private theorem part0_conj :
    stepVsOpt 19 (buildEsLayers (unpackCkpt 19 ck19_9).vs 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) = ck19_10.vs ∧
    stepV1UpOpt 19 (buildEsLayers (unpackCkpt 19 ck19_9).vs 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) = ck19_10.v1Up := by
  have h := check0_ok; unfold check0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hes := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildEsLayersF_eq ck19_9.vs 19
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_compat (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact_compat 19 ck19_9.v2Up) 19
  rw [hes] at h
  exact ⟨(_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepVsFast_eq he2).symm.trans h.1, (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV1UpFast_eq (by decide) he2).symm.trans h.2⟩

theorem part0_vs : stepVsOpt 19 (buildEsLayers (unpackCkpt 19 ck19_9).vs 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) = ck19_10.vs := part0_conj.1
theorem part0_v1 : stepV1UpOpt 19 (buildEsLayers (unpackCkpt 19 ck19_9).vs 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) = ck19_10.v1Up := part0_conj.2

def check_a : Bool :=
  _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast 19 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF (symmV1 19 ck19_9.v1Up) 19)
    (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact 19 ck19_9.v2Up) 19) 0 4 == ck19_10.v2Up.take 4

theorem check_a_ok : check_a = true := by decide +kernel

theorem part_v2_a : stepV2SliceOpt 19 (buildE1Layers (unpackCkpt 19 ck19_9).v1 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) 0 4 = ck19_10.v2Up.take 4 := by
  have h := check_a_ok; unfold check_a at h
  have he1 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE1LayersF_trunc (symmV1 19 ck19_9.v1Up) 19 19 (by decide)
  have he2 := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.buildE2LayersF_trunc (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.repackV2Compact_compat 19 ck19_9.v2Up) 19 19 (by decide)
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepV2SliceFast_eq_trunc (by decide) (by decide) (by decide) he1 he2).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_100a
