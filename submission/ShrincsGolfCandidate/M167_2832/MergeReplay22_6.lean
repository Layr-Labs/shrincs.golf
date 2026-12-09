import ShrincsGolfCandidate.M167_2832.MergeReplayDataH

/-! # Kernel checks of the pair recursion (`MergeReplay22_6.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c22_6_s : chkVs 22 (unpackCkpt 22 ck22_5) ck22_6 = true := by decide +kernel
theorem c22_6_v0 : chkV1 22 (unpackCkpt 22 ck22_5) ck22_6 0 15 = true := by decide +kernel
theorem c22_6_v1 : chkV1 22 (unpackCkpt 22 ck22_5) ck22_6 15 3 = true := by decide +kernel
theorem c22_6_v2 : chkV1 22 (unpackCkpt 22 ck22_5) ck22_6 18 3 = true := by decide +kernel
theorem c22_6_v3 : chkV1 22 (unpackCkpt 22 ck22_5) ck22_6 21 2 = true := by decide +kernel
theorem c22_6_0 : chkS 22 (unpackCkpt 22 ck22_5) ck22_6 0 2 = true := by decide +kernel
theorem c22_6_1 : chkS 22 (unpackCkpt 22 ck22_5) ck22_6 2 1 = true := by decide +kernel
theorem c22_6_2 : chkS 22 (unpackCkpt 22 ck22_5) ck22_6 3 1 = true := by decide +kernel
theorem c22_6_3 : chkS 22 (unpackCkpt 22 ck22_5) ck22_6 4 1 = true := by decide +kernel
theorem c22_6_4 : chkS 22 (unpackCkpt 22 ck22_5) ck22_6 5 1 = true := by decide +kernel
theorem c22_6_5 : chkS 22 (unpackCkpt 22 ck22_5) ck22_6 6 1 = true := by decide +kernel
theorem c22_6_6 : chkS 22 (unpackCkpt 22 ck22_5) ck22_6 7 1 = true := by decide +kernel
theorem c22_6_7 : chkS 22 (unpackCkpt 22 ck22_5) ck22_6 8 1 = true := by decide +kernel
theorem c22_6_8 : chkS 22 (unpackCkpt 22 ck22_5) ck22_6 9 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
