import ShrincsGolfCandidate.M167_2832.MergeReplayDataB

/-! # Kernel checks of the pair recursion (`MergeReplay15_6.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c15_6_s : chkVs 15 (unpackCkpt 15 ck15_5) ck15_6 = true := by decide +kernel
theorem c15_6_v0 : chkV1 15 (unpackCkpt 15 ck15_5) ck15_6 0 16 = true := by decide +kernel
theorem c15_6_0 : chkS 15 (unpackCkpt 15 ck15_5) ck15_6 0 4 = true := by decide +kernel
theorem c15_6_1 : chkS 15 (unpackCkpt 15 ck15_5) ck15_6 4 4 = true := by decide +kernel
theorem c15_7_s : chkVs 15 (unpackCkpt 15 ck15_6) ck15_7 = true := by decide +kernel
theorem c15_7_v0 : chkV1 15 (unpackCkpt 15 ck15_6) ck15_7 0 16 = true := by decide +kernel
theorem c15_7_0 : chkS 15 (unpackCkpt 15 ck15_6) ck15_7 0 4 = true := by decide +kernel
theorem c15_7_1 : chkS 15 (unpackCkpt 15 ck15_6) ck15_7 4 4 = true := by decide +kernel
theorem c15_8_s : chkVs 15 (unpackCkpt 15 ck15_7) ck15_8 = true := by decide +kernel
theorem c15_8_v0 : chkV1 15 (unpackCkpt 15 ck15_7) ck15_8 0 16 = true := by decide +kernel
theorem c15_8_0 : chkS 15 (unpackCkpt 15 ck15_7) ck15_8 0 4 = true := by decide +kernel
theorem c15_8_1 : chkS 15 (unpackCkpt 15 ck15_7) ck15_8 4 4 = true := by decide +kernel
theorem c15_9_s : chkVs 15 (unpackCkpt 15 ck15_8) ck15_9 = true := by decide +kernel
theorem c15_9_v0 : chkV1 15 (unpackCkpt 15 ck15_8) ck15_9 0 16 = true := by decide +kernel
theorem c15_9_0 : chkS 15 (unpackCkpt 15 ck15_8) ck15_9 0 4 = true := by decide +kernel
theorem c15_9_1 : chkS 15 (unpackCkpt 15 ck15_8) ck15_9 4 4 = true := by decide +kernel
theorem c15_10_s : chkVs 15 (unpackCkpt 15 ck15_9) ck15_10 = true := by decide +kernel
theorem c15_10_v0 : chkV1 15 (unpackCkpt 15 ck15_9) ck15_10 0 16 = true := by decide +kernel
theorem c15_10_0 : chkS 15 (unpackCkpt 15 ck15_9) ck15_10 0 4 = true := by decide +kernel
theorem c15_10_1 : chkS 15 (unpackCkpt 15 ck15_9) ck15_10 4 4 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
