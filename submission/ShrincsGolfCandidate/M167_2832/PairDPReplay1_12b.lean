import ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay1_12b
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataA
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkStep : Bool :=
  let r := stepCkpt 12 (iterMidOpt 12 2 (unpackCkpt 12 ck12_3))
  (r.vs == ck12_6.vs) && (r.v1Up == ck12_6.v1Up) && (r.v2Up == ck12_6.v2Up)

theorem check_ok : checkStep = true := by decide +kernel

theorem step_12_3_6 :
    iterMidOpt 12 3 (unpackCkpt 12 ck12_3) = unpackCkpt 12 ck12_6 := by
  have h := check_ok; unfold checkStep at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hck : stepCkpt 12 (iterMidOpt 12 2 (unpackCkpt 12 ck12_3)) = ck12_6 := by
    cases h1 : stepCkpt 12 (iterMidOpt 12 2 (unpackCkpt 12 ck12_3))
    cases h2 : ck12_6
    simp only [h1, h2] at h
    simp only [PairCkpt.mk.injEq]; exact ⟨h.1.1, h.1.2, h.2⟩
  rw [show (3 : Nat) = 2 + 1 by rfl, iterMidOpt_add, iterMidOpt_one]
  exact stepPairOpt_of_ckpt hck

end ShrincsGolfCandidate.M167_2832.PairDPReplay1_12b
