import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_rb
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRootB : Bool :=
  step0DiffSliceOpt 19 (unpackCkpt 19 ck19_10) 6 4 == 0x1c6e6c0c7c6db5fb74d15fefea78449cafca4000000000000000000000000000000000000000000000

theorem check_ok : checkRootB = true := by decide +kernel

theorem rootDiffB : step0DiffSliceOpt 19 (unpackCkpt 19 ck19_10) 6 4 = 0x1c6e6c0c7c6db5fb74d15fefea78449cafca4000000000000000000000000000000000000000000000 := by
  have h := check_ok; unfold checkRootB at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_rb
