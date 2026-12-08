import ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay4_10abc
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkA : Bool :=
  let st := (unpackCkpt 17 ck17_9)
  let esL := buildEsLayers st.vs 17
  let e1L := buildE1Layers st.v1 17
  let e2L := buildE2Layers st.v2 17
  (stepVsOpt 17 esL e2L == ck17_10.vs) &&
  (stepV1UpOpt 17 esL e2L == ck17_10.v1Up) &&
  (stepV2SliceOpt 17 e1L e2L 0 3 == ck17_10.v2Up.take 3)

theorem checkA_ok : checkA = true := by decide +kernel

private theorem partA_conj :
    stepVsOpt 17 (buildEsLayers (unpackCkpt 17 ck17_9).vs 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) = ck17_10.vs ∧
    stepV1UpOpt 17 (buildEsLayers (unpackCkpt 17 ck17_9).vs 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) = ck17_10.v1Up ∧
    stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_9).v1 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) 0 3 = ck17_10.v2Up.take 3 := by
  have h := checkA_ok; unfold checkA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem partA_vs : stepVsOpt 17 (buildEsLayers (unpackCkpt 17 ck17_9).vs 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) = ck17_10.vs := partA_conj.1
theorem partA_v1 : stepV1UpOpt 17 (buildEsLayers (unpackCkpt 17 ck17_9).vs 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) = ck17_10.v1Up := partA_conj.2.1
theorem part_v2_a : stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_9).v1 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) 0 3 = ck17_10.v2Up.take 3 := partA_conj.2.2

def check_b : Bool :=
  let st := (unpackCkpt 17 ck17_9)
  stepV2SliceOpt 17 (buildE1Layers st.v1 17) (buildE2Layers st.v2 17) 3 3 == (ck17_10.v2Up.drop 3).take 3

theorem check_b_ok : check_b = true := by decide +kernel

theorem part_v2_b : stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_9).v1 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) 3 3 = (ck17_10.v2Up.drop 3).take 3 := by
  have h := check_b_ok; unfold check_b at h; dsimp only at h
  exact beq_iff_eq.mp h

def check_c : Bool :=
  let st := (unpackCkpt 17 ck17_9)
  stepV2SliceOpt 17 (buildE1Layers st.v1 17) (buildE2Layers st.v2 17) 6 3 == ck17_10.v2Up.drop 6

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 17 (buildE1Layers (unpackCkpt 17 ck17_9).v1 17) (buildE2Layers (unpackCkpt 17 ck17_9).v2 17) 6 3 = ck17_10.v2Up.drop 6 := by
  have h := check_c_ok; unfold check_c at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay4_10abc
