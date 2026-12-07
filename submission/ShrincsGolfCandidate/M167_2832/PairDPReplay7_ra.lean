import ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
namespace ShrincsGolfCandidate.M167_2832.PairDPReplay7_ra
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPFastReplay
open ShrincsGolfCandidate.M167_2832.PairDPReplayDataF2
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkRootA : Bool :=
  let st := unpackCkpt 20 ck20_10
  (step0SameOpt 20 st == 0xba10b8ebf0e2ee31ae49600a3dcfacc13c192dc9be00000000000000000000000000000000000000000000) &&
  (step0DiffSliceOpt 20 st 0 6 == 0x3612863176a677e256e6489de44263181c896844400000000000000000000000000000000000000000000)

theorem check_ok : checkRootA = true := by decide +kernel

private theorem conjA :
    step0SameOpt 20 (unpackCkpt 20 ck20_10) = 0xba10b8ebf0e2ee31ae49600a3dcfacc13c192dc9be00000000000000000000000000000000000000000000 ∧
    step0DiffSliceOpt 20 (unpackCkpt 20 ck20_10) 0 6 = 0x3612863176a677e256e6489de44263181c896844400000000000000000000000000000000000000000000 := by
  have h := check_ok; unfold checkRootA at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem rootSame : step0SameOpt 20 (unpackCkpt 20 ck20_10) = 0xba10b8ebf0e2ee31ae49600a3dcfacc13c192dc9be00000000000000000000000000000000000000000000 := conjA.1
theorem rootDiffA : step0DiffSliceOpt 20 (unpackCkpt 20 ck20_10) 0 6 = 0x3612863176a677e256e6489de44263181c896844400000000000000000000000000000000000000000000 := conjA.2

end ShrincsGolfCandidate.M167_2832.PairDPReplay7_ra
