import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
import ShrincsGolfCandidate.M167_2832.PairDPFastV2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_1
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep0 : Bool :=
  let r := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFastState 13 (initPairStateFast 13)
  (r.vs == ck13_1.vs) && (r.v1Up == ck13_1.v1Up) && (r.v2Up == ck13_1.v2Up)

theorem check_ok0 : checkStep0 = true := by decide +kernel

theorem step_13_0_1 :
    iterMidOpt 13 1 (initPairStateFast 13) = unpackCkpt 13 ck13_1 := by
  have h := check_ok0; unfold checkStep0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFastState 13 (initPairStateFast 13) = ck13_1 := by
    cases h1 : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFastState 13 (initPairStateFast 13)
    cases h2 : ck13_1
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFastState_eq (by decide)] at hck
  rw [show (1 : Nat) = 0 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

def checkStep1 : Bool :=
  let r := _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 13 ck13_1
  (r.vs == ck13_2.vs) && (r.v1Up == ck13_2.v1Up) && (r.v2Up == ck13_2.v2Up)

theorem check_ok1 : checkStep1 = true := by decide +kernel

theorem step_13_1_2 :
    iterMidOpt 13 1 (unpackCkpt 13 ck13_1) = unpackCkpt 13 ck13_2 := by
  have h := check_ok1; unfold checkStep1 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 13 ck13_1 = ck13_2 := by
    cases h1 : _root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast 13 ck13_1
    cases h2 : ck13_2
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [_root_.ShrincsGolfCandidate.M167_2832.PairDPFastV2.stepCkptFast_eq (by decide) ck13_1] at hck
  rw [show (1 : Nat) = 0 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_1
