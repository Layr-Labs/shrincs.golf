import ShrincsGolfCandidate.M167_2832.MergeReplayDataB

/-! # Kernel checks of the pair recursion (`MergeReplay15_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s15 : (step0SameOpt 15 (unpackCkpt 15 ck15_10) == 0x5ec376828f071ecf4c98f01c0ddaa6a8e6060000000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d15_0 : (step0DiffSliceOpt 15 (unpackCkpt 15 ck15_10) 0 3 == 0x44f7b68edfe97e9e91e06d5a0bfbb637e00000000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d15_1 : (step0DiffSliceOpt 15 (unpackCkpt 15 ck15_10) 3 5 == 0x26756fda0895b1a4075ae3dde4dcc08f140000000000000000000000000000000000000000000000000) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
