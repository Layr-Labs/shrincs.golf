import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay2_r
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := step0AndRootOpt 15 (unpackCkpt 15 ck15_10) == 628688055125829658250315
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_15 : step0AndRootOpt 15 (unpackCkpt 15 ck15_10) = 628688055125829658250315 := by
  have h := check_ok; unfold checkRoot at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay2_r
