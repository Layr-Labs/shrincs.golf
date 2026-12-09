import ShrincsGolfCandidate.M167_2832.MergeReplayDataD

/-! # Kernel checks of the pair recursion (`MergeReplay18_9.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c18_9_s : chkVs 18 (unpackCkpt 18 ck18_8) ck18_9 = true := by decide +kernel
theorem c18_9_v0 : chkV1 18 (unpackCkpt 18 ck18_8) ck18_9 0 15 = true := by decide +kernel
theorem c18_9_v1 : chkV1 18 (unpackCkpt 18 ck18_8) ck18_9 15 4 = true := by decide +kernel
theorem c18_9_0 : chkS 18 (unpackCkpt 18 ck18_8) ck18_9 0 3 = true := by decide +kernel
theorem c18_9_1 : chkS 18 (unpackCkpt 18 ck18_8) ck18_9 3 1 = true := by decide +kernel
theorem c18_9_2 : chkS 18 (unpackCkpt 18 ck18_8) ck18_9 4 2 = true := by decide +kernel
theorem c18_9_3 : chkS 18 (unpackCkpt 18 ck18_8) ck18_9 6 1 = true := by decide +kernel
theorem c18_9_4 : chkS 18 (unpackCkpt 18 ck18_8) ck18_9 7 3 = true := by decide +kernel
theorem c18_10_s : chkVs 18 (unpackCkpt 18 ck18_9) ck18_10 = true := by decide +kernel
theorem c18_10_v0 : chkV1 18 (unpackCkpt 18 ck18_9) ck18_10 0 15 = true := by decide +kernel
theorem c18_10_v1 : chkV1 18 (unpackCkpt 18 ck18_9) ck18_10 15 4 = true := by decide +kernel
theorem c18_10_0 : chkS 18 (unpackCkpt 18 ck18_9) ck18_10 0 3 = true := by decide +kernel
theorem c18_10_1 : chkS 18 (unpackCkpt 18 ck18_9) ck18_10 3 1 = true := by decide +kernel
theorem c18_10_2 : chkS 18 (unpackCkpt 18 ck18_9) ck18_10 4 2 = true := by decide +kernel
theorem c18_10_3 : chkS 18 (unpackCkpt 18 ck18_9) ck18_10 6 1 = true := by decide +kernel
theorem c18_10_4 : chkS 18 (unpackCkpt 18 ck18_9) ck18_10 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
