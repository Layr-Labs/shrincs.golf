import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_14r
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast 14 ck14_10 == 199169712959345192468597
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_14 : step0AndRootOpt 14 (unpackCkpt 14 ck14_10) = 199169712959345192468597 := by
  have h := check_ok; unfold checkRoot at h
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast_eq ck14_10).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_14r
