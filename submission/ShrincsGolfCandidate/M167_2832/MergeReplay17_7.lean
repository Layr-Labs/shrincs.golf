import ShrincsGolfCandidate.M167_2832.MergeReplayDataC

/-! # Kernel checks of the pair recursion (`MergeReplay17_7.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c17_7_s : chkVs 17 (unpackCkpt 17 ck17_6) ck17_7 = true := by decide +kernel
theorem c17_7_v0 : chkV1 17 (unpackCkpt 17 ck17_6) ck17_7 0 15 = true := by decide +kernel
theorem c17_7_v1 : chkV1 17 (unpackCkpt 17 ck17_6) ck17_7 15 3 = true := by decide +kernel
theorem c17_7_0 : chkS 17 (unpackCkpt 17 ck17_6) ck17_7 0 3 = true := by decide +kernel
theorem c17_7_1 : chkS 17 (unpackCkpt 17 ck17_6) ck17_7 3 2 = true := by decide +kernel
theorem c17_7_2 : chkS 17 (unpackCkpt 17 ck17_6) ck17_7 5 4 = true := by decide +kernel
theorem c17_8_s : chkVs 17 (unpackCkpt 17 ck17_7) ck17_8 = true := by decide +kernel
theorem c17_8_v0 : chkV1 17 (unpackCkpt 17 ck17_7) ck17_8 0 15 = true := by decide +kernel
theorem c17_8_v1 : chkV1 17 (unpackCkpt 17 ck17_7) ck17_8 15 3 = true := by decide +kernel
theorem c17_8_0 : chkS 17 (unpackCkpt 17 ck17_7) ck17_8 0 3 = true := by decide +kernel
theorem c17_8_1 : chkS 17 (unpackCkpt 17 ck17_7) ck17_8 3 2 = true := by decide +kernel
theorem c17_8_2 : chkS 17 (unpackCkpt 17 ck17_7) ck17_8 5 4 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
