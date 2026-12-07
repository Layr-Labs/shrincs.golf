import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_10e
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def check_e : Bool :=
  let st := (unpackCkpt 21 ck21_9)
  stepV2SliceOpt 21 (buildE1Layers st.v1 21) (buildE2Layers st.v2 21) 6 1 == (ck21_10.v2Up.drop 6).take 1

theorem check_e_ok : check_e = true := by decide +kernel

theorem part_v2_e : stepV2SliceOpt 21 (buildE1Layers (unpackCkpt 21 ck21_9).v1 21) (buildE2Layers (unpackCkpt 21 ck21_9).v2 21) 6 1 = (ck21_10.v2Up.drop 6).take 1 := by
  have h := check_e_ok; unfold check_e at h; dsimp only at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_10e
