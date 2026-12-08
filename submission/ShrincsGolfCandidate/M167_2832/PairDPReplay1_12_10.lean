import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_12_10
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep0 : Bool :=
  let r := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 12 2 ck12_8
  (r.vs == ck12_10.vs) && (r.v1Up == ck12_10.v1Up) && (r.v2Up == ck12_10.v2Up)

theorem check_ok0 : checkStep0 = true := by decide +kernel

theorem step_12_8_10 :
    iterMidOpt 12 2 (unpackCkpt 12 ck12_8) = unpackCkpt 12 ck12_10 := by
  have h := check_ok0; unfold checkStep0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 12 2 ck12_8 = ck12_10 := by
    cases h1 : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast 12 2 ck12_8
    cases h2 : ck12_10
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFast_eq (by decide) 2 ck12_8).symm.trans (congrArg (unpackCkpt 12) hck)

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_12_10
