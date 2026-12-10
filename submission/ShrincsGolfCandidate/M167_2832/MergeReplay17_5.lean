import ShrincsGolfCandidate.M167_2832.MergeReplayDataC

/-! # Kernel checks of the pair recursion (`MergeReplay17_5.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c17_5_s : chkVs 17 (unpackCkpt 17 ck17_4) ck17_5 = true := by decide +kernel
theorem c17_5_v0 : chkV1 17 (unpackCkpt 17 ck17_4) ck17_5 0 15 = true := by decide +kernel
theorem c17_5_v1 : chkV1 17 (unpackCkpt 17 ck17_4) ck17_5 15 3 = true := by decide +kernel
theorem c17_5_0 : chkS 17 (unpackCkpt 17 ck17_4) ck17_5 0 3 = true := by decide +kernel
theorem c17_5_1 : chkS 17 (unpackCkpt 17 ck17_4) ck17_5 3 2 = true := by decide +kernel
theorem c17_5_2 : chkS 17 (unpackCkpt 17 ck17_4) ck17_5 5 4 = true := by decide +kernel
theorem c17_6_s : chkVs 17 (unpackCkpt 17 ck17_5) ck17_6 = true := by decide +kernel
theorem c17_6_v0 : chkV1 17 (unpackCkpt 17 ck17_5) ck17_6 0 15 = true := by decide +kernel
theorem c17_6_v1 : chkV1 17 (unpackCkpt 17 ck17_5) ck17_6 15 3 = true := by decide +kernel
theorem c17_6_0 : chkS 17 (unpackCkpt 17 ck17_5) ck17_6 0 3 = true := by decide +kernel
theorem c17_6_1 : chkS 17 (unpackCkpt 17 ck17_5) ck17_6 3 2 = true := by decide +kernel
theorem c17_6_2 : chkS 17 (unpackCkpt 17 ck17_5) ck17_6 5 4 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
