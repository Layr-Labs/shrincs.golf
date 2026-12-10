import ShrincsGolfCandidate.M167_2832.MergeReplayDataB

/-! # Kernel checks of the pair recursion (`MergeReplay15_1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c15_1_s : chkVs 15 (initPairStateFast 15) ck15_1 = true := by decide +kernel
theorem c15_1_v0 : chkV1 15 (initPairStateFast 15) ck15_1 0 16 = true := by decide +kernel
theorem c15_1_0 : chkS 15 (initPairStateFast 15) ck15_1 0 4 = true := by decide +kernel
theorem c15_1_1 : chkS 15 (initPairStateFast 15) ck15_1 4 4 = true := by decide +kernel
theorem c15_2_s : chkVs 15 (unpackCkpt 15 ck15_1) ck15_2 = true := by decide +kernel
theorem c15_2_v0 : chkV1 15 (unpackCkpt 15 ck15_1) ck15_2 0 16 = true := by decide +kernel
theorem c15_2_0 : chkS 15 (unpackCkpt 15 ck15_1) ck15_2 0 4 = true := by decide +kernel
theorem c15_2_1 : chkS 15 (unpackCkpt 15 ck15_1) ck15_2 4 4 = true := by decide +kernel
theorem c15_3_s : chkVs 15 (unpackCkpt 15 ck15_2) ck15_3 = true := by decide +kernel
theorem c15_3_v0 : chkV1 15 (unpackCkpt 15 ck15_2) ck15_3 0 16 = true := by decide +kernel
theorem c15_3_0 : chkS 15 (unpackCkpt 15 ck15_2) ck15_3 0 4 = true := by decide +kernel
theorem c15_3_1 : chkS 15 (unpackCkpt 15 ck15_2) ck15_3 4 4 = true := by decide +kernel
theorem c15_4_s : chkVs 15 (unpackCkpt 15 ck15_3) ck15_4 = true := by decide +kernel
theorem c15_4_v0 : chkV1 15 (unpackCkpt 15 ck15_3) ck15_4 0 16 = true := by decide +kernel
theorem c15_4_0 : chkS 15 (unpackCkpt 15 ck15_3) ck15_4 0 4 = true := by decide +kernel
theorem c15_4_1 : chkS 15 (unpackCkpt 15 ck15_3) ck15_4 4 4 = true := by decide +kernel
theorem c15_5_s : chkVs 15 (unpackCkpt 15 ck15_4) ck15_5 = true := by decide +kernel
theorem c15_5_v0 : chkV1 15 (unpackCkpt 15 ck15_4) ck15_5 0 16 = true := by decide +kernel
theorem c15_5_0 : chkS 15 (unpackCkpt 15 ck15_4) ck15_5 0 4 = true := by decide +kernel
theorem c15_5_1 : chkS 15 (unpackCkpt 15 ck15_4) ck15_5 4 4 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
