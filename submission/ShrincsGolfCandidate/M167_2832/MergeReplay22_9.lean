import ShrincsGolfCandidate.M167_2832.MergeReplayDataH

/-! # Kernel checks of the pair recursion (`MergeReplay22_9.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c22_9_s : chkVs 22 (unpackCkpt 22 ck22_8) ck22_9 = true := by decide +kernel
theorem c22_9_v0 : chkV1 22 (unpackCkpt 22 ck22_8) ck22_9 0 15 = true := by decide +kernel
theorem c22_9_v1 : chkV1 22 (unpackCkpt 22 ck22_8) ck22_9 15 3 = true := by decide +kernel
theorem c22_9_v2 : chkV1 22 (unpackCkpt 22 ck22_8) ck22_9 18 3 = true := by decide +kernel
theorem c22_9_v3 : chkV1 22 (unpackCkpt 22 ck22_8) ck22_9 21 2 = true := by decide +kernel
theorem c22_9_0 : chkS 22 (unpackCkpt 22 ck22_8) ck22_9 0 2 = true := by decide +kernel
theorem c22_9_1 : chkS 22 (unpackCkpt 22 ck22_8) ck22_9 2 1 = true := by decide +kernel
theorem c22_9_2 : chkS 22 (unpackCkpt 22 ck22_8) ck22_9 3 1 = true := by decide +kernel
theorem c22_9_3 : chkS 22 (unpackCkpt 22 ck22_8) ck22_9 4 1 = true := by decide +kernel
theorem c22_9_4 : chkS 22 (unpackCkpt 22 ck22_8) ck22_9 5 1 = true := by decide +kernel
theorem c22_9_5 : chkS 22 (unpackCkpt 22 ck22_8) ck22_9 6 1 = true := by decide +kernel
theorem c22_9_6 : chkS 22 (unpackCkpt 22 ck22_8) ck22_9 7 1 = true := by decide +kernel
theorem c22_9_7 : chkS 22 (unpackCkpt 22 ck22_8) ck22_9 8 1 = true := by decide +kernel
theorem c22_9_8 : chkS 22 (unpackCkpt 22 ck22_8) ck22_9 9 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
