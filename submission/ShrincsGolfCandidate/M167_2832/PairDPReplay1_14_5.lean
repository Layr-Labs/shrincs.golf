import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_5
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep0 : Bool :=
  let r := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_8
  (r.vs == ck14_9.vs) && (r.v1Up == ck14_9.v1Up) && (r.v2Up == ck14_9.v2Up)

theorem check_ok0 : checkStep0 = true := by decide +kernel

theorem step_14_8_9 :
    iterMidOpt 14 1 (unpackCkpt 14 ck14_8) = unpackCkpt 14 ck14_9 := by
  have h := check_ok0; unfold checkStep0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_8 = ck14_9 := by
    cases h1 : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_8
    cases h2 : ck14_9
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast_eq (by decide) ck14_8] at hck
  rw [show (1 : Nat) = 0 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

def checkStep1 : Bool :=
  let r := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_9
  (r.vs == ck14_10.vs) && (r.v1Up == ck14_10.v1Up) && (r.v2Up == ck14_10.v2Up)

theorem check_ok1 : checkStep1 = true := by decide +kernel

theorem step_14_9_10 :
    iterMidOpt 14 1 (unpackCkpt 14 ck14_9) = unpackCkpt 14 ck14_10 := by
  have h := check_ok1; unfold checkStep1 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_9 = ck14_10 := by
    cases h1 : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_9
    cases h2 : ck14_10
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast_eq (by decide) ck14_9] at hck
  rw [show (1 : Nat) = 0 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_5
