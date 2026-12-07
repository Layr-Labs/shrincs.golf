import ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay4_1a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkA : Bool :=
  let st := (initPairStateFast 17)
  let esL := buildEsLayers st.vs 17
  let e1L := buildE1Layers st.v1 17
  let e2L := buildE2Layers st.v2 17
  (stepVsOpt 17 esL e2L == ck17_1.vs) &&
  (stepV1UpOpt 17 esL e2L == ck17_1.v1Up) &&
  (stepV2SliceOpt 17 e1L e2L 0 5 == ck17_1.v2Up.take 5)

theorem checkA_ok : checkA = true := by decide +kernel

private theorem partA_conj :
    stepVsOpt 17 (buildEsLayers (initPairStateFast 17).vs 17) (buildE2Layers (initPairStateFast 17).v2 17) = ck17_1.vs ∧
    stepV1UpOpt 17 (buildEsLayers (initPairStateFast 17).vs 17) (buildE2Layers (initPairStateFast 17).v2 17) = ck17_1.v1Up ∧
    stepV2SliceOpt 17 (buildE1Layers (initPairStateFast 17).v1 17) (buildE2Layers (initPairStateFast 17).v2 17) 0 5 = ck17_1.v2Up.take 5 := by
  have h := checkA_ok; unfold checkA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem partA_vs : stepVsOpt 17 (buildEsLayers (initPairStateFast 17).vs 17) (buildE2Layers (initPairStateFast 17).v2 17) = ck17_1.vs := partA_conj.1
theorem partA_v1 : stepV1UpOpt 17 (buildEsLayers (initPairStateFast 17).vs 17) (buildE2Layers (initPairStateFast 17).v2 17) = ck17_1.v1Up := partA_conj.2.1
theorem partA_v2a : stepV2SliceOpt 17 (buildE1Layers (initPairStateFast 17).v1 17) (buildE2Layers (initPairStateFast 17).v2 17) 0 5 = ck17_1.v2Up.take 5 := partA_conj.2.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay4_1a
