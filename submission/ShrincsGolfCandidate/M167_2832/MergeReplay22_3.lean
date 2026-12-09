import ShrincsGolfCandidate.M167_2832.MergeReplayDataH

/-! # Kernel checks of the pair recursion (`MergeReplay22_3.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c22_3_s : chkVs 22 (unpackCkpt 22 ck22_2) ck22_3 = true := by decide +kernel
theorem c22_3_v0 : chkV1 22 (unpackCkpt 22 ck22_2) ck22_3 0 15 = true := by decide +kernel
theorem c22_3_v1 : chkV1 22 (unpackCkpt 22 ck22_2) ck22_3 15 3 = true := by decide +kernel
theorem c22_3_v2 : chkV1 22 (unpackCkpt 22 ck22_2) ck22_3 18 3 = true := by decide +kernel
theorem c22_3_v3 : chkV1 22 (unpackCkpt 22 ck22_2) ck22_3 21 2 = true := by decide +kernel
theorem c22_3_0 : chkS 22 (unpackCkpt 22 ck22_2) ck22_3 0 2 = true := by decide +kernel
theorem c22_3_1 : chkS 22 (unpackCkpt 22 ck22_2) ck22_3 2 1 = true := by decide +kernel
theorem c22_3_2 : chkS 22 (unpackCkpt 22 ck22_2) ck22_3 3 1 = true := by decide +kernel
theorem c22_3_3 : chkS 22 (unpackCkpt 22 ck22_2) ck22_3 4 1 = true := by decide +kernel
theorem c22_3_4 : chkS 22 (unpackCkpt 22 ck22_2) ck22_3 5 1 = true := by decide +kernel
theorem c22_3_5 : chkS 22 (unpackCkpt 22 ck22_2) ck22_3 6 1 = true := by decide +kernel
theorem c22_3_6 : chkS 22 (unpackCkpt 22 ck22_2) ck22_3 7 1 = true := by decide +kernel
theorem c22_3_7 : chkS 22 (unpackCkpt 22 ck22_2) ck22_3 8 1 = true := by decide +kernel
theorem c22_3_8 : chkS 22 (unpackCkpt 22 ck22_2) ck22_3 9 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
