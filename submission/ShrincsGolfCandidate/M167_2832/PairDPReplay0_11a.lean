import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_11a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep : Bool :=
  let r := stepCkpt 11 (iterMidOpt 11 3 (initPairStateFast 11))
  (r.vs == ck11_4.vs) && (r.v1Up == ck11_4.v1Up) && (r.v2Up == ck11_4.v2Up)

theorem check_ok : checkStep = true := by decide +kernel

theorem step_11_0_4 :
    iterMidOpt 11 4 (initPairStateFast 11) = unpackCkpt 11 ck11_4 := by
  have h := check_ok; unfold checkStep at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : stepCkpt 11 (iterMidOpt 11 3 (initPairStateFast 11)) = ck11_4 := by
    cases h1 : stepCkpt 11 (iterMidOpt 11 3 (initPairStateFast 11))
    cases h2 : ck11_4
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [show (4 : Nat) = 3 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_11a
