import ShrincsGolfCandidate.M167_2832.MergeReplayDataC

/-! # Kernel checks of the pair recursion (`MergeReplay17_3.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c17_3_s : chkVs 17 (unpackCkpt 17 ck17_2) ck17_3 = true := by decide +kernel
theorem c17_3_v0 : chkV1 17 (unpackCkpt 17 ck17_2) ck17_3 0 15 = true := by decide +kernel
theorem c17_3_v1 : chkV1 17 (unpackCkpt 17 ck17_2) ck17_3 15 3 = true := by decide +kernel
theorem c17_3_0 : chkS 17 (unpackCkpt 17 ck17_2) ck17_3 0 3 = true := by decide +kernel
theorem c17_3_1 : chkS 17 (unpackCkpt 17 ck17_2) ck17_3 3 2 = true := by decide +kernel
theorem c17_3_2 : chkS 17 (unpackCkpt 17 ck17_2) ck17_3 5 4 = true := by decide +kernel
theorem c17_4_s : chkVs 17 (unpackCkpt 17 ck17_3) ck17_4 = true := by decide +kernel
theorem c17_4_v0 : chkV1 17 (unpackCkpt 17 ck17_3) ck17_4 0 15 = true := by decide +kernel
theorem c17_4_v1 : chkV1 17 (unpackCkpt 17 ck17_3) ck17_4 15 3 = true := by decide +kernel
theorem c17_4_0 : chkS 17 (unpackCkpt 17 ck17_3) ck17_4 0 3 = true := by decide +kernel
theorem c17_4_1 : chkS 17 (unpackCkpt 17 ck17_3) ck17_4 3 2 = true := by decide +kernel
theorem c17_4_2 : chkS 17 (unpackCkpt 17 ck17_3) ck17_4 5 4 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
