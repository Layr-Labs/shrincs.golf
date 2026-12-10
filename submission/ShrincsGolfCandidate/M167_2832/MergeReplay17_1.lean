import ShrincsGolfCandidate.M167_2832.MergeReplayDataC

/-! # Kernel checks of the pair recursion (`MergeReplay17_1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c17_1_s : chkVs 17 (initPairStateFast 17) ck17_1 = true := by decide +kernel
theorem c17_1_v0 : chkV1 17 (initPairStateFast 17) ck17_1 0 15 = true := by decide +kernel
theorem c17_1_v1 : chkV1 17 (initPairStateFast 17) ck17_1 15 3 = true := by decide +kernel
theorem c17_1_0 : chkS 17 (initPairStateFast 17) ck17_1 0 3 = true := by decide +kernel
theorem c17_1_1 : chkS 17 (initPairStateFast 17) ck17_1 3 2 = true := by decide +kernel
theorem c17_1_2 : chkS 17 (initPairStateFast 17) ck17_1 5 4 = true := by decide +kernel
theorem c17_2_s : chkVs 17 (unpackCkpt 17 ck17_1) ck17_2 = true := by decide +kernel
theorem c17_2_v0 : chkV1 17 (unpackCkpt 17 ck17_1) ck17_2 0 15 = true := by decide +kernel
theorem c17_2_v1 : chkV1 17 (unpackCkpt 17 ck17_1) ck17_2 15 3 = true := by decide +kernel
theorem c17_2_0 : chkS 17 (unpackCkpt 17 ck17_1) ck17_2 0 3 = true := by decide +kernel
theorem c17_2_1 : chkS 17 (unpackCkpt 17 ck17_1) ck17_2 3 2 = true := by decide +kernel
theorem c17_2_2 : chkS 17 (unpackCkpt 17 ck17_1) ck17_2 5 4 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
