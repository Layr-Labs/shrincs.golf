import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_10
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check0 : Bool :=
  let st := (initPairStateFast 21)
  let esL := buildEsLayers st.vs 21
  let e2L := buildE2Layers st.v2 21
  (stepVsOpt 21 esL e2L == ck21_1.vs) &&
  (stepV1UpOpt 21 esL e2L == ck21_1.v1Up)

theorem check0_ok : check0 = true := by decide +kernel

private theorem part0_conj :
    stepVsOpt 21 (buildEsLayers (initPairStateFast 21).vs 21) (buildE2Layers (initPairStateFast 21).v2 21) = ck21_1.vs ∧
    stepV1UpOpt 21 (buildEsLayers (initPairStateFast 21).vs 21) (buildE2Layers (initPairStateFast 21).v2 21) = ck21_1.v1Up := by
  have h := check0_ok; unfold check0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem part0_vs : stepVsOpt 21 (buildEsLayers (initPairStateFast 21).vs 21) (buildE2Layers (initPairStateFast 21).v2 21) = ck21_1.vs := part0_conj.1
theorem part0_v1 : stepV1UpOpt 21 (buildEsLayers (initPairStateFast 21).vs 21) (buildE2Layers (initPairStateFast 21).v2 21) = ck21_1.v1Up := part0_conj.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_10
