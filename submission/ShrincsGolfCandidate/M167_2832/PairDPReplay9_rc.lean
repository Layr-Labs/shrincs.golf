import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay9_rc
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRootC : Bool :=
  step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 9 3 == 0x324d42d78f27a0e20670e99b2c21a664d700000000000000000000000000000000000000000000

theorem check_ok : checkRootC = true := by decide +kernel

theorem rootDiffC : step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 9 3 = 0x324d42d78f27a0e20670e99b2c21a664d700000000000000000000000000000000000000000000 := by
  have h := check_ok; unfold checkRootC at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay9_rc
