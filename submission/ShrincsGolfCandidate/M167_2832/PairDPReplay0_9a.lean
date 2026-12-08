import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_9a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep0 : Bool :=
  let r := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFastFromInit 9 4
  (r.vs == ck9_5.vs) && (r.v1Up == ck9_5.v1Up) && (r.v2Up == ck9_5.v2Up)

theorem check_ok0 : checkStep0 = true := by decide +kernel

theorem step_9_0_5 :
    iterMidOpt 9 5 (initPairStateFast 9) = unpackCkpt 9 ck9_5 := by
  have h := check_ok0; unfold checkStep0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFastFromInit 9 4 = ck9_5 := by
    cases h1 : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFastFromInit 9 4
    cases h2 : ck9_5
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  exact (_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.iterCkptFastFromInit_eq (by decide) 4).symm.trans (congrArg (unpackCkpt 9) hck)

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_9a
