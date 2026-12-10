import ShrincsGolfCandidate.M167_2832.MergeReplayDataC

/-! # Kernel checks of the pair recursion (`MergeReplay16_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s16 : (step0SameOpt 16 (unpackCkpt 16 ck16_10) == 0xec5ec54e45cd973a608307e156f8d0eefd2d9000000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d16_0 : (step0DiffSliceOpt 16 (unpackCkpt 16 ck16_10) 0 4 == 0x127700e8d51284d7ce14541b4bb5fa1d7640000000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d16_1 : (step0DiffSliceOpt 16 (unpackCkpt 16 ck16_10) 4 5 == 0xd178d89ab75f1260eb29bcb7fde5a16404000000000000000000000000000000000000000000000000) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
