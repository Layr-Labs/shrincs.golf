import ShrincsGolfCandidate.M167_2832.MergeReplayDataD

/-! # Kernel checks of the pair recursion (`MergeReplay18_7.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c18_7_s : chkVs 18 (unpackCkpt 18 ck18_6) ck18_7 = true := by decide +kernel
theorem c18_7_v0 : chkV1 18 (unpackCkpt 18 ck18_6) ck18_7 0 15 = true := by decide +kernel
theorem c18_7_v1 : chkV1 18 (unpackCkpt 18 ck18_6) ck18_7 15 4 = true := by decide +kernel
theorem c18_7_0 : chkS 18 (unpackCkpt 18 ck18_6) ck18_7 0 3 = true := by decide +kernel
theorem c18_7_1 : chkS 18 (unpackCkpt 18 ck18_6) ck18_7 3 1 = true := by decide +kernel
theorem c18_7_2 : chkS 18 (unpackCkpt 18 ck18_6) ck18_7 4 2 = true := by decide +kernel
theorem c18_7_3 : chkS 18 (unpackCkpt 18 ck18_6) ck18_7 6 1 = true := by decide +kernel
theorem c18_7_4 : chkS 18 (unpackCkpt 18 ck18_6) ck18_7 7 3 = true := by decide +kernel
theorem c18_8_s : chkVs 18 (unpackCkpt 18 ck18_7) ck18_8 = true := by decide +kernel
theorem c18_8_v0 : chkV1 18 (unpackCkpt 18 ck18_7) ck18_8 0 15 = true := by decide +kernel
theorem c18_8_v1 : chkV1 18 (unpackCkpt 18 ck18_7) ck18_8 15 4 = true := by decide +kernel
theorem c18_8_0 : chkS 18 (unpackCkpt 18 ck18_7) ck18_8 0 3 = true := by decide +kernel
theorem c18_8_1 : chkS 18 (unpackCkpt 18 ck18_7) ck18_8 3 1 = true := by decide +kernel
theorem c18_8_2 : chkS 18 (unpackCkpt 18 ck18_7) ck18_8 4 2 = true := by decide +kernel
theorem c18_8_3 : chkS 18 (unpackCkpt 18 ck18_7) ck18_8 6 1 = true := by decide +kernel
theorem c18_8_4 : chkS 18 (unpackCkpt 18 ck18_7) ck18_8 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
