import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay7_rb
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRootB : Bool :=
  step0DiffSliceOpt 20 (unpackCkpt 20 ck20_10) 6 5 == 0x6603477732dfbbc084e1e18fcbb1581f15b6f400000000000000000000000000000000000000000000

theorem check_ok : checkRootB = true := by decide +kernel

theorem rootDiffB : step0DiffSliceOpt 20 (unpackCkpt 20 ck20_10) 6 5 = 0x6603477732dfbbc084e1e18fcbb1581f15b6f400000000000000000000000000000000000000000000 := by
  have h := check_ok; unfold checkRootB at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay7_rb
