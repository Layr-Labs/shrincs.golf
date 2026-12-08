import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_9b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast 9 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 9 5 ck9_5) == 680819398005049573220
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_9 : step0AndRootOpt 9 (iterMidOpt 9 5 (unpackCkpt 9 ck9_5)) = 680819398005049573220 := by
  have h := check_ok; unfold checkRoot at h
  have hr := (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast_eq (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 9 5 ck9_5)).symm.trans (beq_iff_eq.mp h)
  rw [_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast_eq (by decide) 5 ck9_5] at hr
  exact hr

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_9b
