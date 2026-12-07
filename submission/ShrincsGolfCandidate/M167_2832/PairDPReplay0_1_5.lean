import ShrincsGolfCandidate.M167_2832.PairDPFastReplay
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_1_5
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def checkDirect : Bool :=
  (runPairOpt 1 == 1) &&
  (runPairOpt 2 == 1191639421860079) &&
  (runPairOpt 3 == 23682893692428311) &&
  (runPairOpt 4 == 253299750165132022) &&
  (runPairOpt 5 == 1913330900878538068)
theorem check_ok : checkDirect = true := by decide +kernel
private theorem conjDirect :
    runPairOpt 1 = 1 ∧
    runPairOpt 2 = 1191639421860079 ∧
    runPairOpt 3 = 23682893692428311 ∧
    runPairOpt 4 = 253299750165132022 ∧
    runPairOpt 5 = 1913330900878538068 := by
  have h := check_ok; unfold checkDirect at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem pairDPVal_1 : pairDPVal 1 = 1 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.1
theorem pairDPVal_2 : pairDPVal 2 = 1191639421860079 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.2.1
theorem pairDPVal_3 : pairDPVal 3 = 23682893692428311 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.2.2.1
theorem pairDPVal_4 : pairDPVal 4 = 253299750165132022 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.2.2.2.1
theorem pairDPVal_5 : pairDPVal 5 = 1913330900878538068 :=
  (runPairOpt_eq (by decide)).symm.trans conjDirect.2.2.2.2
end ShrincsGolfCandidate.M167_2832.PairDPReplay0_1_5
