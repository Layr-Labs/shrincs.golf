import ShrincsGolfCandidate.M167_2832.MergeReplayDataE

/-! # Kernel checks of the pair recursion (`MergeReplay19_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s19 : (step0SameOpt 19 (unpackCkpt 19 ck19_10) == 0xbae9016d357b1866d0311590f46ad7136684546a5000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d19_0 : (step0DiffSliceOpt 19 (unpackCkpt 19 ck19_10) 0 3 == 0xb3e3b05cdf037d8249a2540c07283c48589421a000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d19_1 : (step0DiffSliceOpt 19 (unpackCkpt 19 ck19_10) 3 2 == 0xaf2314cdc8a5b086351629c12b80236d3e4f4bc000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d19_2 : (step0DiffSliceOpt 19 (unpackCkpt 19 ck19_10) 5 5 == 0x1bc2ba03cc8baf8b6a1c0db8d3c0d5b4eea658000000000000000000000000000000000000000000000) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
