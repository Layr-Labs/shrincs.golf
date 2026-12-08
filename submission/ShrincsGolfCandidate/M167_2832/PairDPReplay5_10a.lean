import ShrincsGolfCandidate.M167_2832.PairDPReplayDataD
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay5_10a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataD
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkA : Bool :=
  let st := (unpackCkpt 18 ck18_9)
  let esL := buildEsLayers st.vs 18
  let e1L := buildE1Layers st.v1 18
  let e2L := buildE2Layers st.v2 18
  (stepVsOpt 18 esL e2L == ck18_10.vs) &&
  (stepV1UpOpt 18 esL e2L == ck18_10.v1Up) &&
  (stepV2SliceOpt 18 e1L e2L 0 4 == ck18_10.v2Up.take 4)

theorem checkA_ok : checkA = true := by decide +kernel

private theorem partA_conj :
    stepVsOpt 18 (buildEsLayers (unpackCkpt 18 ck18_9).vs 18) (buildE2Layers (unpackCkpt 18 ck18_9).v2 18) = ck18_10.vs ∧
    stepV1UpOpt 18 (buildEsLayers (unpackCkpt 18 ck18_9).vs 18) (buildE2Layers (unpackCkpt 18 ck18_9).v2 18) = ck18_10.v1Up ∧
    stepV2SliceOpt 18 (buildE1Layers (unpackCkpt 18 ck18_9).v1 18) (buildE2Layers (unpackCkpt 18 ck18_9).v2 18) 0 4 = ck18_10.v2Up.take 4 := by
  have h := checkA_ok; unfold checkA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem partA_vs : stepVsOpt 18 (buildEsLayers (unpackCkpt 18 ck18_9).vs 18) (buildE2Layers (unpackCkpt 18 ck18_9).v2 18) = ck18_10.vs := partA_conj.1
theorem partA_v1 : stepV1UpOpt 18 (buildEsLayers (unpackCkpt 18 ck18_9).vs 18) (buildE2Layers (unpackCkpt 18 ck18_9).v2 18) = ck18_10.v1Up := partA_conj.2.1
theorem partA_v2a : stepV2SliceOpt 18 (buildE1Layers (unpackCkpt 18 ck18_9).v1 18) (buildE2Layers (unpackCkpt 18 ck18_9).v2 18) 0 4 = ck18_10.v2Up.take 4 := partA_conj.2.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay5_10a
