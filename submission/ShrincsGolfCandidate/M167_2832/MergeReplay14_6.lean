import ShrincsGolfCandidate.M167_2832.MergeReplayDataA
import ShrincsGolfCandidate.M167_2832.MergeReplayDataB

/-! # Kernel checks of the pair recursion (`MergeReplay14_6.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c14_6_s : chkVs 14 (unpackCkpt 14 ck14_5) ck14_6 = true := by decide +kernel
theorem c14_6_v0 : chkV1 14 (unpackCkpt 14 ck14_5) ck14_6 0 15 = true := by decide +kernel
theorem c14_6_0 : chkS 14 (unpackCkpt 14 ck14_5) ck14_6 0 3 = true := by decide +kernel
theorem c14_6_1 : chkS 14 (unpackCkpt 14 ck14_5) ck14_6 3 5 = true := by decide +kernel
theorem c14_7_s : chkVs 14 (unpackCkpt 14 ck14_6) ck14_7 = true := by decide +kernel
theorem c14_7_v0 : chkV1 14 (unpackCkpt 14 ck14_6) ck14_7 0 15 = true := by decide +kernel
theorem c14_7_0 : chkS 14 (unpackCkpt 14 ck14_6) ck14_7 0 3 = true := by decide +kernel
theorem c14_7_1 : chkS 14 (unpackCkpt 14 ck14_6) ck14_7 3 5 = true := by decide +kernel
theorem c14_8_s : chkVs 14 (unpackCkpt 14 ck14_7) ck14_8 = true := by decide +kernel
theorem c14_8_v0 : chkV1 14 (unpackCkpt 14 ck14_7) ck14_8 0 15 = true := by decide +kernel
theorem c14_8_0 : chkS 14 (unpackCkpt 14 ck14_7) ck14_8 0 3 = true := by decide +kernel
theorem c14_8_1 : chkS 14 (unpackCkpt 14 ck14_7) ck14_8 3 5 = true := by decide +kernel
theorem c14_9_s : chkVs 14 (unpackCkpt 14 ck14_8) ck14_9 = true := by decide +kernel
theorem c14_9_v0 : chkV1 14 (unpackCkpt 14 ck14_8) ck14_9 0 15 = true := by decide +kernel
theorem c14_9_0 : chkS 14 (unpackCkpt 14 ck14_8) ck14_9 0 3 = true := by decide +kernel
theorem c14_9_1 : chkS 14 (unpackCkpt 14 ck14_8) ck14_9 3 5 = true := by decide +kernel
theorem c14_10_s : chkVs 14 (unpackCkpt 14 ck14_9) ck14_10 = true := by decide +kernel
theorem c14_10_v0 : chkV1 14 (unpackCkpt 14 ck14_9) ck14_10 0 15 = true := by decide +kernel
theorem c14_10_0 : chkS 14 (unpackCkpt 14 ck14_9) ck14_10 0 3 = true := by decide +kernel
theorem c14_10_1 : chkS 14 (unpackCkpt 14 ck14_9) ck14_10 3 5 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
