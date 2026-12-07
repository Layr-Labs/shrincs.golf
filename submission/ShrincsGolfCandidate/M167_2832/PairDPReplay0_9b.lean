import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_9b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := step0AndRootOpt 9 (iterMidOpt 9 5 (unpackCkpt 9 ck9_5)) == 576636065761644827435
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_9 : step0AndRootOpt 9 (iterMidOpt 9 5 (unpackCkpt 9 ck9_5)) = 576636065761644827435 := by
  have h := check_ok; unfold checkRoot at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_9b
