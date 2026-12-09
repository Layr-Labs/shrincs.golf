import ShrincsGolfCandidate.M167_2832.MergeReplayDataG

/-! # Kernel checks of the pair recursion (`MergeReplay21_2.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c21_2_s : chkVs 21 (unpackCkpt 21 ck21_1) ck21_2 = true := by decide +kernel
theorem c21_2_v0 : chkV1 21 (unpackCkpt 21 ck21_1) ck21_2 0 15 = true := by decide +kernel
theorem c21_2_v1 : chkV1 21 (unpackCkpt 21 ck21_1) ck21_2 15 3 = true := by decide +kernel
theorem c21_2_v2 : chkV1 21 (unpackCkpt 21 ck21_1) ck21_2 18 4 = true := by decide +kernel
theorem c21_2_0 : chkS 21 (unpackCkpt 21 ck21_1) ck21_2 0 2 = true := by decide +kernel
theorem c21_2_1 : chkS 21 (unpackCkpt 21 ck21_1) ck21_2 2 1 = true := by decide +kernel
theorem c21_2_2 : chkS 21 (unpackCkpt 21 ck21_1) ck21_2 3 1 = true := by decide +kernel
theorem c21_2_3 : chkS 21 (unpackCkpt 21 ck21_1) ck21_2 4 1 = true := by decide +kernel
theorem c21_2_4 : chkS 21 (unpackCkpt 21 ck21_1) ck21_2 5 1 = true := by decide +kernel
theorem c21_2_5 : chkS 21 (unpackCkpt 21 ck21_1) ck21_2 6 1 = true := by decide +kernel
theorem c21_2_6 : chkS 21 (unpackCkpt 21 ck21_1) ck21_2 7 1 = true := by decide +kernel
theorem c21_2_7 : chkS 21 (unpackCkpt 21 ck21_1) ck21_2 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
