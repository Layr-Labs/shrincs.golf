import ShrincsGolfCandidate.M167_2832.MergeReplayDataF

/-! # Kernel checks of the pair recursion (`MergeReplay20_9.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c20_9_s : chkVs 20 (unpackCkpt 20 ck20_8) ck20_9 = true := by decide +kernel
theorem c20_9_v0 : chkV1 20 (unpackCkpt 20 ck20_8) ck20_9 0 15 = true := by decide +kernel
theorem c20_9_v1 : chkV1 20 (unpackCkpt 20 ck20_8) ck20_9 15 3 = true := by decide +kernel
theorem c20_9_v2 : chkV1 20 (unpackCkpt 20 ck20_8) ck20_9 18 3 = true := by decide +kernel
theorem c20_9_0 : chkS 20 (unpackCkpt 20 ck20_8) ck20_9 0 2 = true := by decide +kernel
theorem c20_9_1 : chkS 20 (unpackCkpt 20 ck20_8) ck20_9 2 1 = true := by decide +kernel
theorem c20_9_2 : chkS 20 (unpackCkpt 20 ck20_8) ck20_9 3 1 = true := by decide +kernel
theorem c20_9_3 : chkS 20 (unpackCkpt 20 ck20_8) ck20_9 4 1 = true := by decide +kernel
theorem c20_9_4 : chkS 20 (unpackCkpt 20 ck20_8) ck20_9 5 1 = true := by decide +kernel
theorem c20_9_5 : chkS 20 (unpackCkpt 20 ck20_8) ck20_9 6 1 = true := by decide +kernel
theorem c20_9_6 : chkS 20 (unpackCkpt 20 ck20_8) ck20_9 7 1 = true := by decide +kernel
theorem c20_9_7 : chkS 20 (unpackCkpt 20 ck20_8) ck20_9 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
