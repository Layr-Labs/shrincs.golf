import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_12a
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep : Bool :=
  let r := stepCkpt 12 (iterMidOpt 12 2 (initPairStateFast 12))
  (r.vs == ck12_3.vs) && (r.v1Up == ck12_3.v1Up) && (r.v2Up == ck12_3.v2Up)

theorem check_ok : checkStep = true := by decide +kernel

theorem step_12_0_3 :
    iterMidOpt 12 3 (initPairStateFast 12) = unpackCkpt 12 ck12_3 := by
  have h := check_ok; unfold checkStep at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : stepCkpt 12 (iterMidOpt 12 2 (initPairStateFast 12)) = ck12_3 := by
    cases h1 : stepCkpt 12 (iterMidOpt 12 2 (initPairStateFast 12))
    cases h2 : ck12_3
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [show (3 : Nat) = 2 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_12a
