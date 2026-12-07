import ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay8_ra
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataG2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRootA : Bool :=
  let st := unpackCkpt 21 ck21_10
  (step0SameOpt 21 st == 0x39f8da5d3c511d4007ab85f7f426c264974cd7eef92e0000000000000000000000000000000000000000000) &&
  (step0DiffSliceOpt 21 st 0 6 == 0x149423b3e9301ee07253352e0b6c21b43ac2031eb1e0000000000000000000000000000000000000000000)

theorem check_ok : checkRootA = true := by decide +kernel

private theorem conjA :
    step0SameOpt 21 (unpackCkpt 21 ck21_10) = 0x39f8da5d3c511d4007ab85f7f426c264974cd7eef92e0000000000000000000000000000000000000000000 ∧
    step0DiffSliceOpt 21 (unpackCkpt 21 ck21_10) 0 6 = 0x149423b3e9301ee07253352e0b6c21b43ac2031eb1e0000000000000000000000000000000000000000000 := by
  have h := check_ok; unfold checkRootA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem rootSame : step0SameOpt 21 (unpackCkpt 21 ck21_10) = 0x39f8da5d3c511d4007ab85f7f426c264974cd7eef92e0000000000000000000000000000000000000000000 := conjA.1
theorem rootDiffA : step0DiffSliceOpt 21 (unpackCkpt 21 ck21_10) 0 6 = 0x149423b3e9301ee07253352e0b6c21b43ac2031eb1e0000000000000000000000000000000000000000000 := conjA.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay8_ra
