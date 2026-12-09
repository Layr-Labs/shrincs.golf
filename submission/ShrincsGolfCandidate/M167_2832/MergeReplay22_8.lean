import ShrincsGolfCandidate.M167_2832.MergeReplayDataH

/-! # Kernel checks of the pair recursion (`MergeReplay22_8.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c22_8_s : chkVs 22 (unpackCkpt 22 ck22_7) ck22_8 = true := by decide +kernel
theorem c22_8_v0 : chkV1 22 (unpackCkpt 22 ck22_7) ck22_8 0 15 = true := by decide +kernel
theorem c22_8_v1 : chkV1 22 (unpackCkpt 22 ck22_7) ck22_8 15 3 = true := by decide +kernel
theorem c22_8_v2 : chkV1 22 (unpackCkpt 22 ck22_7) ck22_8 18 3 = true := by decide +kernel
theorem c22_8_v3 : chkV1 22 (unpackCkpt 22 ck22_7) ck22_8 21 2 = true := by decide +kernel
theorem c22_8_0 : chkS 22 (unpackCkpt 22 ck22_7) ck22_8 0 2 = true := by decide +kernel
theorem c22_8_1 : chkS 22 (unpackCkpt 22 ck22_7) ck22_8 2 1 = true := by decide +kernel
theorem c22_8_2 : chkS 22 (unpackCkpt 22 ck22_7) ck22_8 3 1 = true := by decide +kernel
theorem c22_8_3 : chkS 22 (unpackCkpt 22 ck22_7) ck22_8 4 1 = true := by decide +kernel
theorem c22_8_4 : chkS 22 (unpackCkpt 22 ck22_7) ck22_8 5 1 = true := by decide +kernel
theorem c22_8_5 : chkS 22 (unpackCkpt 22 ck22_7) ck22_8 6 1 = true := by decide +kernel
theorem c22_8_6 : chkS 22 (unpackCkpt 22 ck22_7) ck22_8 7 1 = true := by decide +kernel
theorem c22_8_7 : chkS 22 (unpackCkpt 22 ck22_7) ck22_8 8 1 = true := by decide +kernel
theorem c22_8_8 : chkS 22 (unpackCkpt 22 ck22_7) ck22_8 9 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
