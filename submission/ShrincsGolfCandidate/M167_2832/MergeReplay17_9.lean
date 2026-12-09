import ShrincsGolfCandidate.M167_2832.MergeReplayDataC

/-! # Kernel checks of the pair recursion (`MergeReplay17_9.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c17_9_s : chkVs 17 (unpackCkpt 17 ck17_8) ck17_9 = true := by decide +kernel
theorem c17_9_v0 : chkV1 17 (unpackCkpt 17 ck17_8) ck17_9 0 15 = true := by decide +kernel
theorem c17_9_v1 : chkV1 17 (unpackCkpt 17 ck17_8) ck17_9 15 3 = true := by decide +kernel
theorem c17_9_0 : chkS 17 (unpackCkpt 17 ck17_8) ck17_9 0 3 = true := by decide +kernel
theorem c17_9_1 : chkS 17 (unpackCkpt 17 ck17_8) ck17_9 3 2 = true := by decide +kernel
theorem c17_9_2 : chkS 17 (unpackCkpt 17 ck17_8) ck17_9 5 4 = true := by decide +kernel
theorem c17_10_s : chkVs 17 (unpackCkpt 17 ck17_9) ck17_10 = true := by decide +kernel
theorem c17_10_v0 : chkV1 17 (unpackCkpt 17 ck17_9) ck17_10 0 15 = true := by decide +kernel
theorem c17_10_v1 : chkV1 17 (unpackCkpt 17 ck17_9) ck17_10 15 3 = true := by decide +kernel
theorem c17_10_0 : chkS 17 (unpackCkpt 17 ck17_9) ck17_10 0 3 = true := by decide +kernel
theorem c17_10_1 : chkS 17 (unpackCkpt 17 ck17_9) ck17_10 3 2 = true := by decide +kernel
theorem c17_10_2 : chkS 17 (unpackCkpt 17 ck17_9) ck17_10 5 4 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
