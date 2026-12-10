import ShrincsGolfCandidate.M167_2832.MergeReplayDataB

/-! # Kernel checks of the pair recursion (`MergeReplay16_1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c16_1_s : chkVs 16 (initPairStateFast 16) ck16_1 = true := by decide +kernel
theorem c16_1_v0 : chkV1 16 (initPairStateFast 16) ck16_1 0 17 = true := by decide +kernel
theorem c16_1_0 : chkS 16 (initPairStateFast 16) ck16_1 0 3 = true := by decide +kernel
theorem c16_1_1 : chkS 16 (initPairStateFast 16) ck16_1 3 2 = true := by decide +kernel
theorem c16_1_2 : chkS 16 (initPairStateFast 16) ck16_1 5 4 = true := by decide +kernel
theorem c16_2_s : chkVs 16 (unpackCkpt 16 ck16_1) ck16_2 = true := by decide +kernel
theorem c16_2_v0 : chkV1 16 (unpackCkpt 16 ck16_1) ck16_2 0 17 = true := by decide +kernel
theorem c16_2_0 : chkS 16 (unpackCkpt 16 ck16_1) ck16_2 0 3 = true := by decide +kernel
theorem c16_2_1 : chkS 16 (unpackCkpt 16 ck16_1) ck16_2 3 2 = true := by decide +kernel
theorem c16_2_2 : chkS 16 (unpackCkpt 16 ck16_1) ck16_2 5 4 = true := by decide +kernel
theorem c16_3_s : chkVs 16 (unpackCkpt 16 ck16_2) ck16_3 = true := by decide +kernel
theorem c16_3_v0 : chkV1 16 (unpackCkpt 16 ck16_2) ck16_3 0 17 = true := by decide +kernel
theorem c16_3_0 : chkS 16 (unpackCkpt 16 ck16_2) ck16_3 0 3 = true := by decide +kernel
theorem c16_3_1 : chkS 16 (unpackCkpt 16 ck16_2) ck16_3 3 2 = true := by decide +kernel
theorem c16_3_2 : chkS 16 (unpackCkpt 16 ck16_2) ck16_3 5 4 = true := by decide +kernel
theorem c16_4_s : chkVs 16 (unpackCkpt 16 ck16_3) ck16_4 = true := by decide +kernel
theorem c16_4_v0 : chkV1 16 (unpackCkpt 16 ck16_3) ck16_4 0 17 = true := by decide +kernel
theorem c16_4_0 : chkS 16 (unpackCkpt 16 ck16_3) ck16_4 0 3 = true := by decide +kernel
theorem c16_4_1 : chkS 16 (unpackCkpt 16 ck16_3) ck16_4 3 2 = true := by decide +kernel
theorem c16_4_2 : chkS 16 (unpackCkpt 16 ck16_3) ck16_4 5 4 = true := by decide +kernel
theorem c16_5_s : chkVs 16 (unpackCkpt 16 ck16_4) ck16_5 = true := by decide +kernel
theorem c16_5_v0 : chkV1 16 (unpackCkpt 16 ck16_4) ck16_5 0 17 = true := by decide +kernel
theorem c16_5_0 : chkS 16 (unpackCkpt 16 ck16_4) ck16_5 0 3 = true := by decide +kernel
theorem c16_5_1 : chkS 16 (unpackCkpt 16 ck16_4) ck16_5 3 2 = true := by decide +kernel
theorem c16_5_2 : chkS 16 (unpackCkpt 16 ck16_4) ck16_5 5 4 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
