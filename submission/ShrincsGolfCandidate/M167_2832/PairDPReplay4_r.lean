import ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay4_r
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataC
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := step0AndRootOpt 17 (unpackCkpt 17 ck17_10) == 1389853457310017370385278
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_17 : step0AndRootOpt 17 (unpackCkpt 17 ck17_10) = 1389853457310017370385278 := by
  have h := check_ok; unfold checkRoot at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay4_r
