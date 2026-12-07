import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_60
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check0 : Bool :=
  let st := (unpackCkpt 21 ck21_5)
  let esL := buildEsLayers st.vs 21
  let e2L := buildE2Layers st.v2 21
  (stepVsOpt 21 esL e2L == ck21_6.vs) &&
  (stepV1UpOpt 21 esL e2L == ck21_6.v1Up)

theorem check0_ok : check0 = true := by decide +kernel

private theorem part0_conj :
    stepVsOpt 21 (buildEsLayers (unpackCkpt 21 ck21_5).vs 21) (buildE2Layers (unpackCkpt 21 ck21_5).v2 21) = ck21_6.vs ∧
    stepV1UpOpt 21 (buildEsLayers (unpackCkpt 21 ck21_5).vs 21) (buildE2Layers (unpackCkpt 21 ck21_5).v2 21) = ck21_6.v1Up := by
  have h := check0_ok; unfold check0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem part0_vs : stepVsOpt 21 (buildEsLayers (unpackCkpt 21 ck21_5).vs 21) (buildE2Layers (unpackCkpt 21 ck21_5).v2 21) = ck21_6.vs := part0_conj.1
theorem part0_v1 : stepV1UpOpt 21 (buildEsLayers (unpackCkpt 21 ck21_5).vs 21) (buildE2Layers (unpackCkpt 21 ck21_5).v2 21) = ck21_6.v1Up := part0_conj.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_60
