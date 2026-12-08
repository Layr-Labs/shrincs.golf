import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_1a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkA : Bool :=
  let st := (initPairStateFast 19)
  let esL := buildEsLayers st.vs 19
  let e1L := buildE1Layers st.v1 19
  let e2L := buildE2Layers st.v2 19
  (stepVsOpt 19 esL e2L == ck19_1.vs) &&
  (stepV1UpOpt 19 esL e2L == ck19_1.v1Up) &&
  (stepV2SliceOpt 19 e1L e2L 0 4 == ck19_1.v2Up.take 4)

theorem checkA_ok : checkA = true := by decide +kernel

private theorem partA_conj :
    stepVsOpt 19 (buildEsLayers (initPairStateFast 19).vs 19) (buildE2Layers (initPairStateFast 19).v2 19) = ck19_1.vs ∧
    stepV1UpOpt 19 (buildEsLayers (initPairStateFast 19).vs 19) (buildE2Layers (initPairStateFast 19).v2 19) = ck19_1.v1Up ∧
    stepV2SliceOpt 19 (buildE1Layers (initPairStateFast 19).v1 19) (buildE2Layers (initPairStateFast 19).v2 19) 0 4 = ck19_1.v2Up.take 4 := by
  have h := checkA_ok; unfold checkA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem partA_vs : stepVsOpt 19 (buildEsLayers (initPairStateFast 19).vs 19) (buildE2Layers (initPairStateFast 19).v2 19) = ck19_1.vs := partA_conj.1
theorem partA_v1 : stepV1UpOpt 19 (buildEsLayers (initPairStateFast 19).vs 19) (buildE2Layers (initPairStateFast 19).v2 19) = ck19_1.v1Up := partA_conj.2.1
theorem partA_v2a : stepV2SliceOpt 19 (buildE1Layers (initPairStateFast 19).v1 19) (buildE2Layers (initPairStateFast 19).v2 19) 0 4 = ck19_1.v2Up.take 4 := partA_conj.2.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_1a
