import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay7_60a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check0 : Bool :=
  let st := (unpackCkpt 20 ck20_5)
  let esL := buildEsLayers st.vs 20
  let e2L := buildE2Layers st.v2 20
  (stepVsOpt 20 esL e2L == ck20_6.vs) &&
  (stepV1UpOpt 20 esL e2L == ck20_6.v1Up)

theorem check0_ok : check0 = true := by decide +kernel

private theorem part0_conj :
    stepVsOpt 20 (buildEsLayers (unpackCkpt 20 ck20_5).vs 20) (buildE2Layers (unpackCkpt 20 ck20_5).v2 20) = ck20_6.vs ∧
    stepV1UpOpt 20 (buildEsLayers (unpackCkpt 20 ck20_5).vs 20) (buildE2Layers (unpackCkpt 20 ck20_5).v2 20) = ck20_6.v1Up := by
  have h := check0_ok; unfold check0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem part0_vs : stepVsOpt 20 (buildEsLayers (unpackCkpt 20 ck20_5).vs 20) (buildE2Layers (unpackCkpt 20 ck20_5).v2 20) = ck20_6.vs := part0_conj.1
theorem part0_v1 : stepV1UpOpt 20 (buildEsLayers (unpackCkpt 20 ck20_5).vs 20) (buildE2Layers (unpackCkpt 20 ck20_5).v2 20) = ck20_6.v1Up := part0_conj.2

def check_a : Bool :=
  let st := (unpackCkpt 20 ck20_5)
  stepV2SliceOpt 20 (buildE1Layers st.v1 20) (buildE2Layers st.v2 20) 0 4 == ck20_6.v2Up.take 4

theorem check_a_ok : check_a = true := by decide +kernel

theorem part_v2_a : stepV2SliceOpt 20 (buildE1Layers (unpackCkpt 20 ck20_5).v1 20) (buildE2Layers (unpackCkpt 20 ck20_5).v2 20) 0 4 = ck20_6.v2Up.take 4 := by
  have h := check_a_ok; unfold check_a at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay7_60a
