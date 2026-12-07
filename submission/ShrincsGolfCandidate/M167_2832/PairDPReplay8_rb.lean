import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_rb
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG1
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRootB : Bool :=
  step0DiffSliceOpt 21 (unpackCkpt 21 ck21_10) 6 5 == 0x1e936edea3391e31d3d5191c18a3e9862aee57d00000000000000000000000000000000000000000000

theorem check_ok : checkRootB = true := by decide +kernel

theorem rootDiffB : step0DiffSliceOpt 21 (unpackCkpt 21 ck21_10) 6 5 = 0x1e936edea3391e31d3d5191c18a3e9862aee57d00000000000000000000000000000000000000000000 := by
  have h := check_ok; unfold checkRootB at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_rb
