import ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay6_ra
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataE
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRootA : Bool :=
  let st := unpackCkpt 19 ck19_10
  (step0SameOpt 19 st == 0x539b016e50147b29c1c72cbe1d32b1155b05d895c000000000000000000000000000000000000000000000) &&
  (step0DiffSliceOpt 19 st 0 6 == 0x158c5c9fa04f0486784d2adfe0a1cbeaaa9862d2000000000000000000000000000000000000000000000)

theorem check_ok : checkRootA = true := by decide +kernel

private theorem conjA :
    step0SameOpt 19 (unpackCkpt 19 ck19_10) = 0x539b016e50147b29c1c72cbe1d32b1155b05d895c000000000000000000000000000000000000000000000 ∧
    step0DiffSliceOpt 19 (unpackCkpt 19 ck19_10) 0 6 = 0x158c5c9fa04f0486784d2adfe0a1cbeaaa9862d2000000000000000000000000000000000000000000000 := by
  have h := check_ok; unfold checkRootA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem rootSame : step0SameOpt 19 (unpackCkpt 19 ck19_10) = 0x539b016e50147b29c1c72cbe1d32b1155b05d895c000000000000000000000000000000000000000000000 := conjA.1
theorem rootDiffA : step0DiffSliceOpt 19 (unpackCkpt 19 ck19_10) 0 6 = 0x158c5c9fa04f0486784d2adfe0a1cbeaaa9862d2000000000000000000000000000000000000000000000 := conjA.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay6_ra
