import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_10cd
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_c : Bool :=
  let st := (unpackCkpt 19 ck19_9)
  stepV2SliceOpt 19 (buildE1Layers st.v1 19) (buildE2Layers st.v2 19) 6 1 == (ck19_10.v2Up.drop 6).take 1

theorem check_c_ok : check_c = true := by decide +kernel

theorem part_v2_c : stepV2SliceOpt 19 (buildE1Layers (unpackCkpt 19 ck19_9).v1 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) 6 1 = (ck19_10.v2Up.drop 6).take 1 := by
  have h := check_c_ok; unfold check_c at h; dsimp only at h
  exact beq_iff_eq.mp h

def check_d : Bool :=
  let st := (unpackCkpt 19 ck19_9)
  stepV2SliceOpt 19 (buildE1Layers st.v1 19) (buildE2Layers st.v2 19) 7 3 == ck19_10.v2Up.drop 7

theorem check_d_ok : check_d = true := by decide +kernel

theorem part_v2_d : stepV2SliceOpt 19 (buildE1Layers (unpackCkpt 19 ck19_9).v1 19) (buildE2Layers (unpackCkpt 19 ck19_9).v2 19) 7 3 = ck19_10.v2Up.drop 7 := by
  have h := check_d_ok; unfold check_d at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_10cd
