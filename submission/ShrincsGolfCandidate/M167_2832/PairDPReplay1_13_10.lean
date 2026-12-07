import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_10
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep : Bool :=
  let r := stepCkpt 13 (iterMidOpt 13 1 (unpackCkpt 13 ck13_8))
  (r.vs == ck13_10.vs) && (r.v1Up == ck13_10.v1Up) && (r.v2Up == ck13_10.v2Up)

theorem check_ok : checkStep = true := by decide +kernel

theorem step_13_8_10 :
    iterMidOpt 13 2 (unpackCkpt 13 ck13_8) = unpackCkpt 13 ck13_10 := by
  have h := check_ok; unfold checkStep at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : stepCkpt 13 (iterMidOpt 13 1 (unpackCkpt 13 ck13_8)) = ck13_10 := by
    cases h1 : stepCkpt 13 (iterMidOpt 13 1 (unpackCkpt 13 ck13_8))
    cases h2 : ck13_10
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [show (2 : Nat) = 1 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_13_10
