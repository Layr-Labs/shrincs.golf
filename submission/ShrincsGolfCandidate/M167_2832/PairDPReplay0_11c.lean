import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_11c
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := step0AndRootOpt 11 (iterMidOpt 11 2 (unpackCkpt 11 ck11_8)) == 7555487416861877029229
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_11 : step0AndRootOpt 11 (iterMidOpt 11 2 (unpackCkpt 11 ck11_8)) = 7555487416861877029229 := by
  have h := check_ok; unfold checkRoot at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_11c
