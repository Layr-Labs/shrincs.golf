import ShrincsGolfCandidate.M167_2832.PairDPFastReplay
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_1_5
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def checkDirect : Bool :=
  (runPairOpt 1 == 1) &&
  (runPairOpt 2 == 529344072557568) &&
  (runPairOpt 3 == 10804316259144273) &&
  (runPairOpt 4 == 119273966293311603) &&
  (runPairOpt 5 == 935946962526426389)
theorem check_ok : checkDirect = true := by decide +kernel
private theorem conjDirect :
    runPairOpt 1 = 1 ∧
    runPairOpt 2 = 529344072557568 ∧
    runPairOpt 3 = 10804316259144273 ∧
    runPairOpt 4 = 119273966293311603 ∧
    runPairOpt 5 = 935946962526426389 := by
  have h := check_ok; unfold checkDirect at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem pairDPVal_1 : pairDPVal 1 = 1 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.1
theorem pairDPVal_2 : pairDPVal 2 = 529344072557568 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.2.1
theorem pairDPVal_3 : pairDPVal 3 = 10804316259144273 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.2.2.1
theorem pairDPVal_4 : pairDPVal 4 = 119273966293311603 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.2.2.2.1
theorem pairDPVal_5 : pairDPVal 5 = 935946962526426389 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.2.2.2.2
end ShrincsGolfCandidate.M167_2832.PairDPReplay0_1_5
