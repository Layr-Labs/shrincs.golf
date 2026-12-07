import ShrincsGolfCandidate.M167_2832.PairDPFastReplay
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_7
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def checkDirect : Bool := runPairOpt 7 == 57654027622794396167
theorem check_ok : checkDirect = true := by decide +kernel
theorem pairDPVal_7 : pairDPVal 7 = 57654027622794396167 := by
  have h := check_ok; unfold checkDirect at h; simp only [beq_iff_eq] at h
  exact (runPairOpt_eq (by decide)).symm.trans h
end ShrincsGolfCandidate.M167_2832.PairDPReplay0_7
