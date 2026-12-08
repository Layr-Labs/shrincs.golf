import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay0_11c
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep0 : Bool :=
  let r := stepCkpt 11 (iterMidOpt 11 2 (unpackCkpt 11 ck11_6))
  (r.vs == ck11_9.vs) && (r.v1Up == ck11_9.v1Up) && (r.v2Up == ck11_9.v2Up)

theorem check_ok0 : checkStep0 = true := by decide +kernel

theorem step_11_6_9 :
    iterMidOpt 11 3 (unpackCkpt 11 ck11_6) = unpackCkpt 11 ck11_9 := by
  have h := check_ok0; unfold checkStep0 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : stepCkpt 11 (iterMidOpt 11 2 (unpackCkpt 11 ck11_6)) = ck11_9 := by
    cases h1 : stepCkpt 11 (iterMidOpt 11 2 (unpackCkpt 11 ck11_6))
    cases h2 : ck11_9
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [show (3 : Nat) = 2 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay0_11c
