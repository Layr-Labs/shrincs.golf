import ShrincsGolfCandidate.M167_2832.MergeReplayDataG

/-! # Kernel checks of the pair recursion (`MergeReplay21_4.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c21_4_s : chkVs 21 (unpackCkpt 21 ck21_3) ck21_4 = true := by decide +kernel
theorem c21_4_v0 : chkV1 21 (unpackCkpt 21 ck21_3) ck21_4 0 15 = true := by decide +kernel
theorem c21_4_v1 : chkV1 21 (unpackCkpt 21 ck21_3) ck21_4 15 3 = true := by decide +kernel
theorem c21_4_v2 : chkV1 21 (unpackCkpt 21 ck21_3) ck21_4 18 4 = true := by decide +kernel
theorem c21_4_0 : chkS 21 (unpackCkpt 21 ck21_3) ck21_4 0 2 = true := by decide +kernel
theorem c21_4_1 : chkS 21 (unpackCkpt 21 ck21_3) ck21_4 2 1 = true := by decide +kernel
theorem c21_4_2 : chkS 21 (unpackCkpt 21 ck21_3) ck21_4 3 1 = true := by decide +kernel
theorem c21_4_3 : chkS 21 (unpackCkpt 21 ck21_3) ck21_4 4 1 = true := by decide +kernel
theorem c21_4_4 : chkS 21 (unpackCkpt 21 ck21_3) ck21_4 5 1 = true := by decide +kernel
theorem c21_4_5 : chkS 21 (unpackCkpt 21 ck21_3) ck21_4 6 1 = true := by decide +kernel
theorem c21_4_6 : chkS 21 (unpackCkpt 21 ck21_3) ck21_4 7 1 = true := by decide +kernel
theorem c21_4_7 : chkS 21 (unpackCkpt 21 ck21_3) ck21_4 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
