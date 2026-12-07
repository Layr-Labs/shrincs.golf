import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_10c
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := step0AndRootOpt 10 (iterMidOpt 10 2 (unpackCkpt 10 ck10_8)) == 2419764885966399094646
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_10 : step0AndRootOpt 10 (iterMidOpt 10 2 (unpackCkpt 10 ck10_8)) = 2419764885966399094646 := by
  have h := check_ok; unfold checkRoot at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_10c
