import ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay9_ra
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataH2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRootA : Bool :=
  let st := unpackCkpt 22 ck22_10
  (step0SameOpt 22 st == 0x358ac826a91f5112e146abf32a7fa9f4eb94f85721d30000000000000000000000000000000000000000000) &&
  (step0DiffSliceOpt 22 st 0 6 == 0x137e4165b2339183f96fab196c0c8a66ed843d4a37a8000000000000000000000000000000000000000000)

theorem check_ok : checkRootA = true := by decide +kernel

private theorem conjA :
    step0SameOpt 22 (unpackCkpt 22 ck22_10) = 0x358ac826a91f5112e146abf32a7fa9f4eb94f85721d30000000000000000000000000000000000000000000 ∧
    step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 0 6 = 0x137e4165b2339183f96fab196c0c8a66ed843d4a37a8000000000000000000000000000000000000000000 := by
  have h := check_ok; unfold checkRootA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem rootSame : step0SameOpt 22 (unpackCkpt 22 ck22_10) = 0x358ac826a91f5112e146abf32a7fa9f4eb94f85721d30000000000000000000000000000000000000000000 := conjA.1
theorem rootDiffA : step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 0 6 = 0x137e4165b2339183f96fab196c0c8a66ed843d4a37a8000000000000000000000000000000000000000000 := conjA.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay9_ra
