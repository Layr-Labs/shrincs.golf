import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay9_rb
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRootB : Bool :=
  step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 6 3 == 0x2919efd98e51cab7570d08f751a64410b1c27d5b6000000000000000000000000000000000000000000

theorem check_ok : checkRootB = true := by decide +kernel

theorem rootDiffB : step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 6 3 = 0x2919efd98e51cab7570d08f751a64410b1c27d5b6000000000000000000000000000000000000000000 := by
  have h := check_ok; unfold checkRootB at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay9_rb
