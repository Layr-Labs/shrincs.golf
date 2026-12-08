import ShrincsGolfCandidate.M167_2832.PairDPFastReplay
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_1_5
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def checkDirect : Bool :=
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 1 == 1) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 2 == 945912609044491) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 3 == 18023676835325000) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 4 == 187181903963340149) &&
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 5 == 1385799721858235520)
theorem check_ok : checkDirect = true := by decide +kernel
private theorem conjDirect :
    _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 1 = 1 ∧
    _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 2 = 945912609044491 ∧
    _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 3 = 18023676835325000 ∧
    _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 4 = 187181903963340149 ∧
    _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast 5 = 1385799721858235520 := by
  have h := check_ok; unfold checkDirect at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem pairDPVal_1 : pairDPVal 1 = 1 :=
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast_eq (by decide)).symm.trans conjDirect.1
theorem pairDPVal_2 : pairDPVal 2 = 945912609044491 :=
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast_eq (by decide)).symm.trans conjDirect.2.1
theorem pairDPVal_3 : pairDPVal 3 = 18023676835325000 :=
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast_eq (by decide)).symm.trans conjDirect.2.2.1
theorem pairDPVal_4 : pairDPVal 4 = 187181903963340149 :=
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast_eq (by decide)).symm.trans conjDirect.2.2.2.1
theorem pairDPVal_5 : pairDPVal 5 = 1385799721858235520 :=
  (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.runPairFast_eq (by decide)).symm.trans conjDirect.2.2.2.2
end ShrincsGolfCandidate.M167_2832.PairDPReplay0_1_5
