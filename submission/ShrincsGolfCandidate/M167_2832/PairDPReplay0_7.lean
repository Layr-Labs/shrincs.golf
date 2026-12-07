import ShrincsGolfCandidate.M167_2832.PairDPFastReplay
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_7
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def checkDirect : Bool := runPairOpt 7 == 56946227050401647477
theorem check_ok : checkDirect = true := by decide +kernel
theorem pairDPVal_7 : pairDPVal 7 = 56946227050401647477 := by
  have h := check_ok; unfold checkDirect at h
  exact (runPairOpt_eq (by decide)).symm.trans (beq_iff_eq.mp h)
end ShrincsGolfCandidate.M167_2832.PairDPReplay0_7
