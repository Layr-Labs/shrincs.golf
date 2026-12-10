import ShrincsGolfCandidate.M167_2832.MergeReplayDataB

/-! # Kernel checks of the pair recursion (`MergeReplay14_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s14 : (step0SameOpt 14 (unpackCkpt 14 ck14_10) == 0x247ca6960db926b0204128aadc6b5d331ad00000000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d14_0 : (step0DiffSliceOpt 14 (unpackCkpt 14 ck14_10) 0 3 == 0x1836948b7e18848ae1c42ad2c1830f33400000000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d14_1 : (step0DiffSliceOpt 14 (unpackCkpt 14 ck14_10) 3 5 == 0xb5e6003f9502a1bb0442c54768a66e5a00000000000000000000000000000000000000000000000000) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
