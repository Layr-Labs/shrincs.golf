import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_12r
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast 12 ck12_10 == 24599919030097559544369
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_12 : step0AndRootOpt 12 (unpackCkpt 12 ck12_10) = 24599919030097559544369 := by
  have h := check_ok; unfold checkRoot at h
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast_eq ck12_10).symm.trans (beq_iff_eq.mp h)

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_12r
