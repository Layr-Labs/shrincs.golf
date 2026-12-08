import ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay2_r
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataB
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast 15 ck15_10 == 529231004208069958212078
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_15 : step0AndRootOpt 15 (unpackCkpt 15 ck15_10) = 529231004208069958212078 := by
  have h := check_ok; unfold checkRoot at h
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast_eq ck15_10).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay2_r
