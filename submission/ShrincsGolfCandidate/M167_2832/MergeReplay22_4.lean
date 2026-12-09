import ShrincsGolfCandidate.M167_2832.MergeReplayDataH

/-! # Kernel checks of the pair recursion (`MergeReplay22_4.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c22_4_s : chkVs 22 (unpackCkpt 22 ck22_3) ck22_4 = true := by decide +kernel
theorem c22_4_v0 : chkV1 22 (unpackCkpt 22 ck22_3) ck22_4 0 15 = true := by decide +kernel
theorem c22_4_v1 : chkV1 22 (unpackCkpt 22 ck22_3) ck22_4 15 3 = true := by decide +kernel
theorem c22_4_v2 : chkV1 22 (unpackCkpt 22 ck22_3) ck22_4 18 3 = true := by decide +kernel
theorem c22_4_v3 : chkV1 22 (unpackCkpt 22 ck22_3) ck22_4 21 2 = true := by decide +kernel
theorem c22_4_0 : chkS 22 (unpackCkpt 22 ck22_3) ck22_4 0 2 = true := by decide +kernel
theorem c22_4_1 : chkS 22 (unpackCkpt 22 ck22_3) ck22_4 2 1 = true := by decide +kernel
theorem c22_4_2 : chkS 22 (unpackCkpt 22 ck22_3) ck22_4 3 1 = true := by decide +kernel
theorem c22_4_3 : chkS 22 (unpackCkpt 22 ck22_3) ck22_4 4 1 = true := by decide +kernel
theorem c22_4_4 : chkS 22 (unpackCkpt 22 ck22_3) ck22_4 5 1 = true := by decide +kernel
theorem c22_4_5 : chkS 22 (unpackCkpt 22 ck22_3) ck22_4 6 1 = true := by decide +kernel
theorem c22_4_6 : chkS 22 (unpackCkpt 22 ck22_3) ck22_4 7 1 = true := by decide +kernel
theorem c22_4_7 : chkS 22 (unpackCkpt 22 ck22_3) ck22_4 8 1 = true := by decide +kernel
theorem c22_4_8 : chkS 22 (unpackCkpt 22 ck22_3) ck22_4 9 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
