import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_6
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep : Bool :=
  let r := stepCkpt 14 (unpackCkpt 14 ck14_5)
  (r.vs == ck14_6.vs) && (r.v1Up == ck14_6.v1Up) && (r.v2Up == ck14_6.v2Up)

theorem check_ok : checkStep = true := by decide +kernel

theorem step_14_5_6 :
    iterMidOpt 14 1 (unpackCkpt 14 ck14_5) = unpackCkpt 14 ck14_6 := by
  have h := check_ok; unfold checkStep at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : stepCkpt 14 (unpackCkpt 14 ck14_5) = ck14_6 := by
    cases h1 : stepCkpt 14 (unpackCkpt 14 ck14_5)
    cases h2 : ck14_6
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [show (1 : Nat) = 0 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_14_6
