import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_10a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep : Bool :=
  let r := stepCkpt 10 (iterMidOpt 10 4 (initPairStateFast 10))
  (r.vs == ck10_5.vs) && (r.v1Up == ck10_5.v1Up) && (r.v2Up == ck10_5.v2Up)

theorem check_ok : checkStep = true := by decide +kernel

theorem step_10_0_5 :
    iterMidOpt 10 5 (initPairStateFast 10) = unpackCkpt 10 ck10_5 := by
  have h := check_ok; unfold checkStep at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : stepCkpt 10 (iterMidOpt 10 4 (initPairStateFast 10)) = ck10_5 := by
    cases h1 : stepCkpt 10 (iterMidOpt 10 4 (initPairStateFast 10))
    cases h2 : ck10_5
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [show (5 : Nat) = 4 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_10a
