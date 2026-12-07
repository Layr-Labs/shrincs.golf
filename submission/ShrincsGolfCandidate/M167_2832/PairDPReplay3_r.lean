import ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay3_r
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := step0AndRootOpt 16 (unpackCkpt 16 ck16_10) == 1700570080226356780023239
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_16 : step0AndRootOpt 16 (unpackCkpt 16 ck16_10) = 1700570080226356780023239 := by
  have h := check_ok; unfold checkRoot at h; exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.PairDPReplay3_r
