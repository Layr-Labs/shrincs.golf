import ShrincsGolfCandidate.M167_2832.MergeReplayDataD

/-! # Kernel checks of the pair recursion (`MergeReplay18_3.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c18_3_s : chkVs 18 (unpackCkpt 18 ck18_2) ck18_3 = true := by decide +kernel
theorem c18_3_v0 : chkV1 18 (unpackCkpt 18 ck18_2) ck18_3 0 15 = true := by decide +kernel
theorem c18_3_v1 : chkV1 18 (unpackCkpt 18 ck18_2) ck18_3 15 4 = true := by decide +kernel
theorem c18_3_0 : chkS 18 (unpackCkpt 18 ck18_2) ck18_3 0 3 = true := by decide +kernel
theorem c18_3_1 : chkS 18 (unpackCkpt 18 ck18_2) ck18_3 3 1 = true := by decide +kernel
theorem c18_3_2 : chkS 18 (unpackCkpt 18 ck18_2) ck18_3 4 2 = true := by decide +kernel
theorem c18_3_3 : chkS 18 (unpackCkpt 18 ck18_2) ck18_3 6 1 = true := by decide +kernel
theorem c18_3_4 : chkS 18 (unpackCkpt 18 ck18_2) ck18_3 7 3 = true := by decide +kernel
theorem c18_4_s : chkVs 18 (unpackCkpt 18 ck18_3) ck18_4 = true := by decide +kernel
theorem c18_4_v0 : chkV1 18 (unpackCkpt 18 ck18_3) ck18_4 0 15 = true := by decide +kernel
theorem c18_4_v1 : chkV1 18 (unpackCkpt 18 ck18_3) ck18_4 15 4 = true := by decide +kernel
theorem c18_4_0 : chkS 18 (unpackCkpt 18 ck18_3) ck18_4 0 3 = true := by decide +kernel
theorem c18_4_1 : chkS 18 (unpackCkpt 18 ck18_3) ck18_4 3 1 = true := by decide +kernel
theorem c18_4_2 : chkS 18 (unpackCkpt 18 ck18_3) ck18_4 4 2 = true := by decide +kernel
theorem c18_4_3 : chkS 18 (unpackCkpt 18 ck18_3) ck18_4 6 1 = true := by decide +kernel
theorem c18_4_4 : chkS 18 (unpackCkpt 18 ck18_3) ck18_4 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
