import ShrincsGolfCandidate.M167_2832.MergeReplayDataG

/-! # Kernel checks of the pair recursion (`MergeReplay21_10.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c21_10_s : chkVs 21 (unpackCkpt 21 ck21_9) ck21_10 = true := by decide +kernel
theorem c21_10_v0 : chkV1 21 (unpackCkpt 21 ck21_9) ck21_10 0 15 = true := by decide +kernel
theorem c21_10_v1 : chkV1 21 (unpackCkpt 21 ck21_9) ck21_10 15 3 = true := by decide +kernel
theorem c21_10_v2 : chkV1 21 (unpackCkpt 21 ck21_9) ck21_10 18 4 = true := by decide +kernel
theorem c21_10_0 : chkS 21 (unpackCkpt 21 ck21_9) ck21_10 0 2 = true := by decide +kernel
theorem c21_10_1 : chkS 21 (unpackCkpt 21 ck21_9) ck21_10 2 1 = true := by decide +kernel
theorem c21_10_2 : chkS 21 (unpackCkpt 21 ck21_9) ck21_10 3 1 = true := by decide +kernel
theorem c21_10_3 : chkS 21 (unpackCkpt 21 ck21_9) ck21_10 4 1 = true := by decide +kernel
theorem c21_10_4 : chkS 21 (unpackCkpt 21 ck21_9) ck21_10 5 1 = true := by decide +kernel
theorem c21_10_5 : chkS 21 (unpackCkpt 21 ck21_9) ck21_10 6 1 = true := by decide +kernel
theorem c21_10_6 : chkS 21 (unpackCkpt 21 ck21_9) ck21_10 7 1 = true := by decide +kernel
theorem c21_10_7 : chkS 21 (unpackCkpt 21 ck21_9) ck21_10 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
