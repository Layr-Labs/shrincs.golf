import ShrincsGolfCandidate.M167_2832.MergeReplayDataF

/-! # Kernel checks of the pair recursion (`MergeReplay20_10.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c20_10_s : chkVs 20 (unpackCkpt 20 ck20_9) ck20_10 = true := by decide +kernel
theorem c20_10_v0 : chkV1 20 (unpackCkpt 20 ck20_9) ck20_10 0 15 = true := by decide +kernel
theorem c20_10_v1 : chkV1 20 (unpackCkpt 20 ck20_9) ck20_10 15 3 = true := by decide +kernel
theorem c20_10_v2 : chkV1 20 (unpackCkpt 20 ck20_9) ck20_10 18 3 = true := by decide +kernel
theorem c20_10_0 : chkS 20 (unpackCkpt 20 ck20_9) ck20_10 0 2 = true := by decide +kernel
theorem c20_10_1 : chkS 20 (unpackCkpt 20 ck20_9) ck20_10 2 1 = true := by decide +kernel
theorem c20_10_2 : chkS 20 (unpackCkpt 20 ck20_9) ck20_10 3 1 = true := by decide +kernel
theorem c20_10_3 : chkS 20 (unpackCkpt 20 ck20_9) ck20_10 4 1 = true := by decide +kernel
theorem c20_10_4 : chkS 20 (unpackCkpt 20 ck20_9) ck20_10 5 1 = true := by decide +kernel
theorem c20_10_5 : chkS 20 (unpackCkpt 20 ck20_9) ck20_10 6 1 = true := by decide +kernel
theorem c20_10_6 : chkS 20 (unpackCkpt 20 ck20_9) ck20_10 7 1 = true := by decide +kernel
theorem c20_10_7 : chkS 20 (unpackCkpt 20 ck20_9) ck20_10 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
