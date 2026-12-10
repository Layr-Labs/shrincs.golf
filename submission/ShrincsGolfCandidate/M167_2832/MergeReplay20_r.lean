import ShrincsGolfCandidate.M167_2832.MergeReplayDataF

/-! # Kernel checks of the pair recursion (`MergeReplay20_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s20 : (step0SameOpt 20 (unpackCkpt 20 ck20_10) == 0x19b0d0903706aaf02c345e64fa3f91f7adb355e499f00000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d20_0 : (step0DiffSliceOpt 20 (unpackCkpt 20 ck20_10) 0 2 == 0xe8aea934f4f5c5d75e85a3a290f3bd013460b1800000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d20_1 : (step0DiffSliceOpt 20 (unpackCkpt 20 ck20_10) 2 2 == 0x30c011ccec259c745679d9334519de31ec8a542f400000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d20_2 : (step0DiffSliceOpt 20 (unpackCkpt 20 ck20_10) 4 2 == 0x56659453e526dacc24f99da302598ae38a07fa2600000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d20_3 : (step0DiffSliceOpt 20 (unpackCkpt 20 ck20_10) 6 5 == 0x2db3fdc515948dbee19605fa92c375f3f183c800000000000000000000000000000000000000000000) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
