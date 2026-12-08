import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_10b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep0 : Bool :=
  let r := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 10 4 ck10_4
  (r.vs == ck10_8.vs) && (r.v1Up == ck10_8.v1Up) && (r.v2Up == ck10_8.v2Up)

theorem check_ok0 : checkStep0 = true := by decide +kernel

theorem step_10_4_8 :
    iterMidOpt 10 4 (unpackCkpt 10 ck10_4) = unpackCkpt 10 ck10_8 := by
  have h := check_ok0; unfold checkStep0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 10 4 ck10_4 = ck10_8 := by
    cases h1 : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 10 4 ck10_4
    cases h2 : ck10_8
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast_eq (by decide) 4 ck10_4).symm.trans (congrArg (unpackCkpt 10) hck)

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_10b
