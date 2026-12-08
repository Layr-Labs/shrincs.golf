import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_11d
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast 11 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 11 1 ck11_9) == 7970795723561436952719
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_11 : step0AndRootOpt 11 (iterMidOpt 11 1 (unpackCkpt 11 ck11_9)) = 7970795723561436952719 := by
  have h := check_ok; unfold checkRoot at h
  have hr := (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast_eq (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 11 1 ck11_9)).symm.trans (beq_iff_eq.mp h)
  rw [_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast_eq (by decide) 1 ck11_9] at hr
  exact hr

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_11d
