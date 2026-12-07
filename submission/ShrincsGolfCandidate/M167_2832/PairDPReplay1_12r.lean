import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_12r
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := step0AndRootOpt 12 (iterMidOpt 12 1 (unpackCkpt 12 ck12_9)) == 24669141700277984675123
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_12 : step0AndRootOpt 12 (iterMidOpt 12 1 (unpackCkpt 12 ck12_9)) = 24669141700277984675123 := by
  have h := check_ok; unfold checkRoot at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_12r
