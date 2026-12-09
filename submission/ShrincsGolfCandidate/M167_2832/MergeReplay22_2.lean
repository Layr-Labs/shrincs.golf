import ShrincsGolfCandidate.M167_2832.MergeReplayDataH

/-! # Kernel checks of the pair recursion (`MergeReplay22_2.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c22_2_s : chkVs 22 (unpackCkpt 22 ck22_1) ck22_2 = true := by decide +kernel
theorem c22_2_v0 : chkV1 22 (unpackCkpt 22 ck22_1) ck22_2 0 15 = true := by decide +kernel
theorem c22_2_v1 : chkV1 22 (unpackCkpt 22 ck22_1) ck22_2 15 3 = true := by decide +kernel
theorem c22_2_v2 : chkV1 22 (unpackCkpt 22 ck22_1) ck22_2 18 3 = true := by decide +kernel
theorem c22_2_v3 : chkV1 22 (unpackCkpt 22 ck22_1) ck22_2 21 2 = true := by decide +kernel
theorem c22_2_0 : chkS 22 (unpackCkpt 22 ck22_1) ck22_2 0 2 = true := by decide +kernel
theorem c22_2_1 : chkS 22 (unpackCkpt 22 ck22_1) ck22_2 2 1 = true := by decide +kernel
theorem c22_2_2 : chkS 22 (unpackCkpt 22 ck22_1) ck22_2 3 1 = true := by decide +kernel
theorem c22_2_3 : chkS 22 (unpackCkpt 22 ck22_1) ck22_2 4 1 = true := by decide +kernel
theorem c22_2_4 : chkS 22 (unpackCkpt 22 ck22_1) ck22_2 5 1 = true := by decide +kernel
theorem c22_2_5 : chkS 22 (unpackCkpt 22 ck22_1) ck22_2 6 1 = true := by decide +kernel
theorem c22_2_6 : chkS 22 (unpackCkpt 22 ck22_1) ck22_2 7 1 = true := by decide +kernel
theorem c22_2_7 : chkS 22 (unpackCkpt 22 ck22_1) ck22_2 8 1 = true := by decide +kernel
theorem c22_2_8 : chkS 22 (unpackCkpt 22 ck22_1) ck22_2 9 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
