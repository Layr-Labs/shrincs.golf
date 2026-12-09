import ShrincsGolfCandidate.M167_2832.MergeReplayDataG

/-! # Kernel checks of the pair recursion (`MergeReplay21_6.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c21_6_s : chkVs 21 (unpackCkpt 21 ck21_5) ck21_6 = true := by decide +kernel
theorem c21_6_v0 : chkV1 21 (unpackCkpt 21 ck21_5) ck21_6 0 15 = true := by decide +kernel
theorem c21_6_v1 : chkV1 21 (unpackCkpt 21 ck21_5) ck21_6 15 3 = true := by decide +kernel
theorem c21_6_v2 : chkV1 21 (unpackCkpt 21 ck21_5) ck21_6 18 4 = true := by decide +kernel
theorem c21_6_0 : chkS 21 (unpackCkpt 21 ck21_5) ck21_6 0 2 = true := by decide +kernel
theorem c21_6_1 : chkS 21 (unpackCkpt 21 ck21_5) ck21_6 2 1 = true := by decide +kernel
theorem c21_6_2 : chkS 21 (unpackCkpt 21 ck21_5) ck21_6 3 1 = true := by decide +kernel
theorem c21_6_3 : chkS 21 (unpackCkpt 21 ck21_5) ck21_6 4 1 = true := by decide +kernel
theorem c21_6_4 : chkS 21 (unpackCkpt 21 ck21_5) ck21_6 5 1 = true := by decide +kernel
theorem c21_6_5 : chkS 21 (unpackCkpt 21 ck21_5) ck21_6 6 1 = true := by decide +kernel
theorem c21_6_6 : chkS 21 (unpackCkpt 21 ck21_5) ck21_6 7 1 = true := by decide +kernel
theorem c21_6_7 : chkS 21 (unpackCkpt 21 ck21_5) ck21_6 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
