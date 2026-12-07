import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_100a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check0 : Bool :=
  let st := (unpackCkpt 19 ck19_9)
  let esL := buildEsLayers st.vs 19
  let e2L := buildE2Layers st.v2 19
  (stepVsOpt 19 esL e2L == ck19_10.vs) &&
  (stepV1UpOpt 19 esL e2L == ck19_10.v1Up)

theorem check0_ok : check0 = true := by decide +kernel

private theorem part0_conj :
    stepVsOpt 19 (buildEsLayers (unpackCkpt 19 ck19_9).vs 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) = ck19_10.vs ∧
    stepV1UpOpt 19 (buildEsLayers (unpackCkpt 19 ck19_9).vs 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) = ck19_10.v1Up := by
  have h := check0_ok; unfold check0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem part0_vs : stepVsOpt 19 (buildEsLayers (unpackCkpt 19 ck19_9).vs 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) = ck19_10.vs := part0_conj.1
theorem part0_v1 : stepV1UpOpt 19 (buildEsLayers (unpackCkpt 19 ck19_9).vs 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) = ck19_10.v1Up := part0_conj.2

def check_a : Bool :=
  let st := (unpackCkpt 19 ck19_9)
  stepV2SliceOpt 19 (buildE1Layers st.v1 19) (buildE2Layers st.v2 19) 0 4 == ck19_10.v2Up.take 4

theorem check_a_ok : check_a = true := by decide +kernel

theorem part_v2_a : stepV2SliceOpt 19 (buildE1Layers (unpackCkpt 19 ck19_9).v1 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) 0 4 = ck19_10.v2Up.take 4 := by
  have h := check_a_ok; unfold check_a at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_100a
