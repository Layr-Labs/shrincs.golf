import ShrincsGolfCandidate.M167_2832.MergeReplayDataH

/-! # Kernel checks of the pair recursion (`MergeReplay22_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s22 : (step0SameOpt 22 (unpackCkpt 22 ck22_10) == 0x73984fbb7b503de8bb9daff63b90f5c13c3620c2faca9000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d22_0 : (step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 0 2 == 0x405f5dde56da16832e2ef2abd31a69cd82ba7d47ac000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d22_1 : (step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 2 2 == 0x107faaff5fd0d0d6adf98389f5bbeb5da004d7989796000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d22_2 : (step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 4 2 == 0x290a88dc3f9de4c55a14949b0755eb24e35197b632c000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d22_3 : (step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 6 2 == 0x29f5f4ee1b9347a5a9d86e63730090ccfad78a054000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d22_4 : (step0DiffSliceOpt 22 (unpackCkpt 22 ck22_10) 8 4 == 0x22d8b436f36e852fe9b3d9bc22570dabf63b48000000000000000000000000000000000000000000) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
