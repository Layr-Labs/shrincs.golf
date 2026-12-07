import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay9_60
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check0 : Bool :=
  let st := (unpackCkpt 22 ck22_5)
  let esL := buildEsLayers st.vs 22
  let e2L := buildE2Layers st.v2 22
  (stepVsOpt 22 esL e2L == ck22_6.vs) &&
  (stepV1UpOpt 22 esL e2L == ck22_6.v1Up)

theorem check0_ok : check0 = true := by decide +kernel

private theorem part0_conj :
    stepVsOpt 22 (buildEsLayers (unpackCkpt 22 ck22_5).vs 22) (buildE2Layers (unpackCkpt 22 ck22_5).v2 22) = ck22_6.vs ∧
    stepV1UpOpt 22 (buildEsLayers (unpackCkpt 22 ck22_5).vs 22) (buildE2Layers (unpackCkpt 22 ck22_5).v2 22) = ck22_6.v1Up := by
  have h := check0_ok; unfold check0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem part0_vs : stepVsOpt 22 (buildEsLayers (unpackCkpt 22 ck22_5).vs 22) (buildE2Layers (unpackCkpt 22 ck22_5).v2 22) = ck22_6.vs := part0_conj.1
theorem part0_v1 : stepV1UpOpt 22 (buildEsLayers (unpackCkpt 22 ck22_5).vs 22) (buildE2Layers (unpackCkpt 22 ck22_5).v2 22) = ck22_6.v1Up := part0_conj.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay9_60
