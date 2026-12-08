import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_2
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep0 : Bool :=
  let r := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_2
  (r.vs == ck14_3.vs) && (r.v1Up == ck14_3.v1Up) && (r.v2Up == ck14_3.v2Up)

theorem check_ok0 : checkStep0 = true := by decide +kernel

theorem step_14_2_3 :
    iterMidOpt 14 1 (unpackCkpt 14 ck14_2) = unpackCkpt 14 ck14_3 := by
  have h := check_ok0; unfold checkStep0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_2 = ck14_3 := by
    cases h1 : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_2
    cases h2 : ck14_3
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast_eq (by decide) ck14_2] at hck
  rw [show (1 : Nat) = 0 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

def checkStep1 : Bool :=
  let r := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_3
  (r.vs == ck14_4.vs) && (r.v1Up == ck14_4.v1Up) && (r.v2Up == ck14_4.v2Up)

theorem check_ok1 : checkStep1 = true := by decide +kernel

theorem step_14_3_4 :
    iterMidOpt 14 1 (unpackCkpt 14 ck14_3) = unpackCkpt 14 ck14_4 := by
  have h := check_ok1; unfold checkStep1 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_3 = ck14_4 := by
    cases h1 : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 14 ck14_3
    cases h2 : ck14_4
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast_eq (by decide) ck14_3] at hck
  rw [show (1 : Nat) = 0 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_2
