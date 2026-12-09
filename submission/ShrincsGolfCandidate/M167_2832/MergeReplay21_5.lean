import ShrincsGolfCandidate.M167_2832.MergeReplayDataG

/-! # Kernel checks of the pair recursion (`MergeReplay21_5.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c21_5_s : chkVs 21 (unpackCkpt 21 ck21_4) ck21_5 = true := by decide +kernel
theorem c21_5_v0 : chkV1 21 (unpackCkpt 21 ck21_4) ck21_5 0 15 = true := by decide +kernel
theorem c21_5_v1 : chkV1 21 (unpackCkpt 21 ck21_4) ck21_5 15 3 = true := by decide +kernel
theorem c21_5_v2 : chkV1 21 (unpackCkpt 21 ck21_4) ck21_5 18 4 = true := by decide +kernel
theorem c21_5_0 : chkS 21 (unpackCkpt 21 ck21_4) ck21_5 0 2 = true := by decide +kernel
theorem c21_5_1 : chkS 21 (unpackCkpt 21 ck21_4) ck21_5 2 1 = true := by decide +kernel
theorem c21_5_2 : chkS 21 (unpackCkpt 21 ck21_4) ck21_5 3 1 = true := by decide +kernel
theorem c21_5_3 : chkS 21 (unpackCkpt 21 ck21_4) ck21_5 4 1 = true := by decide +kernel
theorem c21_5_4 : chkS 21 (unpackCkpt 21 ck21_4) ck21_5 5 1 = true := by decide +kernel
theorem c21_5_5 : chkS 21 (unpackCkpt 21 ck21_4) ck21_5 6 1 = true := by decide +kernel
theorem c21_5_6 : chkS 21 (unpackCkpt 21 ck21_4) ck21_5 7 1 = true := by decide +kernel
theorem c21_5_7 : chkS 21 (unpackCkpt 21 ck21_4) ck21_5 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
