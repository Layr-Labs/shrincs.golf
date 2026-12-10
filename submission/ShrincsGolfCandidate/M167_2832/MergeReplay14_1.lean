import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay14_1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c14_1_s : chkVs 14 (initPairStateFast 14) ck14_1 = true := by decide +kernel
theorem c14_1_v0 : chkV1 14 (initPairStateFast 14) ck14_1 0 15 = true := by decide +kernel
theorem c14_1_0 : chkS 14 (initPairStateFast 14) ck14_1 0 3 = true := by decide +kernel
theorem c14_1_1 : chkS 14 (initPairStateFast 14) ck14_1 3 5 = true := by decide +kernel
theorem c14_2_s : chkVs 14 (unpackCkpt 14 ck14_1) ck14_2 = true := by decide +kernel
theorem c14_2_v0 : chkV1 14 (unpackCkpt 14 ck14_1) ck14_2 0 15 = true := by decide +kernel
theorem c14_2_0 : chkS 14 (unpackCkpt 14 ck14_1) ck14_2 0 3 = true := by decide +kernel
theorem c14_2_1 : chkS 14 (unpackCkpt 14 ck14_1) ck14_2 3 5 = true := by decide +kernel
theorem c14_3_s : chkVs 14 (unpackCkpt 14 ck14_2) ck14_3 = true := by decide +kernel
theorem c14_3_v0 : chkV1 14 (unpackCkpt 14 ck14_2) ck14_3 0 15 = true := by decide +kernel
theorem c14_3_0 : chkS 14 (unpackCkpt 14 ck14_2) ck14_3 0 3 = true := by decide +kernel
theorem c14_3_1 : chkS 14 (unpackCkpt 14 ck14_2) ck14_3 3 5 = true := by decide +kernel
theorem c14_4_s : chkVs 14 (unpackCkpt 14 ck14_3) ck14_4 = true := by decide +kernel
theorem c14_4_v0 : chkV1 14 (unpackCkpt 14 ck14_3) ck14_4 0 15 = true := by decide +kernel
theorem c14_4_0 : chkS 14 (unpackCkpt 14 ck14_3) ck14_4 0 3 = true := by decide +kernel
theorem c14_4_1 : chkS 14 (unpackCkpt 14 ck14_3) ck14_4 3 5 = true := by decide +kernel
theorem c14_5_s : chkVs 14 (unpackCkpt 14 ck14_4) ck14_5 = true := by decide +kernel
theorem c14_5_v0 : chkV1 14 (unpackCkpt 14 ck14_4) ck14_5 0 15 = true := by decide +kernel
theorem c14_5_0 : chkS 14 (unpackCkpt 14 ck14_4) ck14_5 0 3 = true := by decide +kernel
theorem c14_5_1 : chkS 14 (unpackCkpt 14 ck14_4) ck14_5 3 5 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
