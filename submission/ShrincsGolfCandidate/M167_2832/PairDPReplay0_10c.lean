import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_10c
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRoot : Bool := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast 10 (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 10 2 ck10_8) == 2419764885966399094646
theorem check_ok : checkRoot = true := by decide +kernel
theorem root_10 : step0AndRootOpt 10 (iterMidOpt 10 2 (unpackCkpt 10 ck10_8)) = 2419764885966399094646 := by
  have h := check_ok; unfold checkRoot at h
  have hr := (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.step0AndRootFast_eq (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 10 2 ck10_8)).symm.trans (beq_iff_eq.mp h)
  rw [_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast_eq (by decide) 2 ck10_8] at hr
  exact hr

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_10c
