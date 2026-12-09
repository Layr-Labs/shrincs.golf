import ShrincsGolfCandidate.M167_2832.MergeReplayDataG

/-! # Kernel checks of the pair recursion (`MergeReplay21_7.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c21_7_s : chkVs 21 (unpackCkpt 21 ck21_6) ck21_7 = true := by decide +kernel
theorem c21_7_v0 : chkV1 21 (unpackCkpt 21 ck21_6) ck21_7 0 15 = true := by decide +kernel
theorem c21_7_v1 : chkV1 21 (unpackCkpt 21 ck21_6) ck21_7 15 3 = true := by decide +kernel
theorem c21_7_v2 : chkV1 21 (unpackCkpt 21 ck21_6) ck21_7 18 4 = true := by decide +kernel
theorem c21_7_0 : chkS 21 (unpackCkpt 21 ck21_6) ck21_7 0 2 = true := by decide +kernel
theorem c21_7_1 : chkS 21 (unpackCkpt 21 ck21_6) ck21_7 2 1 = true := by decide +kernel
theorem c21_7_2 : chkS 21 (unpackCkpt 21 ck21_6) ck21_7 3 1 = true := by decide +kernel
theorem c21_7_3 : chkS 21 (unpackCkpt 21 ck21_6) ck21_7 4 1 = true := by decide +kernel
theorem c21_7_4 : chkS 21 (unpackCkpt 21 ck21_6) ck21_7 5 1 = true := by decide +kernel
theorem c21_7_5 : chkS 21 (unpackCkpt 21 ck21_6) ck21_7 6 1 = true := by decide +kernel
theorem c21_7_6 : chkS 21 (unpackCkpt 21 ck21_6) ck21_7 7 1 = true := by decide +kernel
theorem c21_7_7 : chkS 21 (unpackCkpt 21 ck21_6) ck21_7 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
