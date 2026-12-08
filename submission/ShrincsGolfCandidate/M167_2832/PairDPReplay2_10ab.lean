import ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay2_10ab
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkA : Bool :=
  let st := (unpackCkpt 15 ck15_9)
  let esL := buildEsLayers st.vs 15
  let e1L := buildE1Layers st.v1 15
  let e2L := buildE2Layers st.v2 15
  (stepVsOpt 15 esL e2L == ck15_10.vs) &&
  (stepV1UpOpt 15 esL e2L == ck15_10.v1Up) &&
  (stepV2SliceOpt 15 e1L e2L 0 4 == ck15_10.v2Up.take 4)

theorem checkA_ok : checkA = true := by decide +kernel

private theorem partA_conj :
    stepVsOpt 15 (buildEsLayers (unpackCkpt 15 ck15_9).vs 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) = ck15_10.vs ∧
    stepV1UpOpt 15 (buildEsLayers (unpackCkpt 15 ck15_9).vs 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) = ck15_10.v1Up ∧
    stepV2SliceOpt 15 (buildE1Layers (unpackCkpt 15 ck15_9).v1 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) 0 4 = ck15_10.v2Up.take 4 := by
  have h := checkA_ok; unfold checkA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem partA_vs : stepVsOpt 15 (buildEsLayers (unpackCkpt 15 ck15_9).vs 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) = ck15_10.vs := partA_conj.1
theorem partA_v1 : stepV1UpOpt 15 (buildEsLayers (unpackCkpt 15 ck15_9).vs 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) = ck15_10.v1Up := partA_conj.2.1
theorem part_v2_a : stepV2SliceOpt 15 (buildE1Layers (unpackCkpt 15 ck15_9).v1 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) 0 4 = ck15_10.v2Up.take 4 := partA_conj.2.2

def check_b : Bool :=
  let st := (unpackCkpt 15 ck15_9)
  stepV2SliceOpt 15 (buildE1Layers st.v1 15) (buildE2Layers st.v2 15) 4 4 == ck15_10.v2Up.drop 4

theorem check_b_ok : check_b = true := by decide +kernel

theorem part_v2_b : stepV2SliceOpt 15 (buildE1Layers (unpackCkpt 15 ck15_9).v1 15) (buildE2Layers (unpackCkpt 15 ck15_9).v2 15) 4 4 = ck15_10.v2Up.drop 4 := by
  have h := check_b_ok; unfold check_b at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay2_10ab
