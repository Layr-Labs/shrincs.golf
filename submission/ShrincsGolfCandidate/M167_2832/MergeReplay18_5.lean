import ShrincsGolfCandidate.M167_2832.MergeReplayDataD

/-! # Kernel checks of the pair recursion (`MergeReplay18_5.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c18_5_s : chkVs 18 (unpackCkpt 18 ck18_4) ck18_5 = true := by decide +kernel
theorem c18_5_v0 : chkV1 18 (unpackCkpt 18 ck18_4) ck18_5 0 15 = true := by decide +kernel
theorem c18_5_v1 : chkV1 18 (unpackCkpt 18 ck18_4) ck18_5 15 4 = true := by decide +kernel
theorem c18_5_0 : chkS 18 (unpackCkpt 18 ck18_4) ck18_5 0 3 = true := by decide +kernel
theorem c18_5_1 : chkS 18 (unpackCkpt 18 ck18_4) ck18_5 3 1 = true := by decide +kernel
theorem c18_5_2 : chkS 18 (unpackCkpt 18 ck18_4) ck18_5 4 2 = true := by decide +kernel
theorem c18_5_3 : chkS 18 (unpackCkpt 18 ck18_4) ck18_5 6 1 = true := by decide +kernel
theorem c18_5_4 : chkS 18 (unpackCkpt 18 ck18_4) ck18_5 7 3 = true := by decide +kernel
theorem c18_6_s : chkVs 18 (unpackCkpt 18 ck18_5) ck18_6 = true := by decide +kernel
theorem c18_6_v0 : chkV1 18 (unpackCkpt 18 ck18_5) ck18_6 0 15 = true := by decide +kernel
theorem c18_6_v1 : chkV1 18 (unpackCkpt 18 ck18_5) ck18_6 15 4 = true := by decide +kernel
theorem c18_6_0 : chkS 18 (unpackCkpt 18 ck18_5) ck18_6 0 3 = true := by decide +kernel
theorem c18_6_1 : chkS 18 (unpackCkpt 18 ck18_5) ck18_6 3 1 = true := by decide +kernel
theorem c18_6_2 : chkS 18 (unpackCkpt 18 ck18_5) ck18_6 4 2 = true := by decide +kernel
theorem c18_6_3 : chkS 18 (unpackCkpt 18 ck18_5) ck18_6 6 1 = true := by decide +kernel
theorem c18_6_4 : chkS 18 (unpackCkpt 18 ck18_5) ck18_6 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
