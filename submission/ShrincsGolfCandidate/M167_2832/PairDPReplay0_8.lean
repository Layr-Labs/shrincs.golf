import ShrincsGolfCandidate.M167_2832.PairDPFastReplay
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_8
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def checkDirect : Bool := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 8 == 175070751049422293887
theorem check_ok : checkDirect = true := by decide +kernel
theorem pairDPVal_8 : pairDPVal 8 = 175070751049422293887 := by
  have h := check_ok; unfold checkDirect at h
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast_eq (by decide)).symm.trans (beq_iff_eq.mp h)
end ShrincsGolfCandidate.M167_2832.PairDPReplay0_8
