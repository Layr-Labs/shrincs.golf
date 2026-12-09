import ShrincsGolfCandidate.M167_2832.MergeReplayDataG

/-! # Kernel checks of the pair recursion (`MergeReplay21_1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c21_1_s : chkVs 21 (initPairStateFast 21) ck21_1 = true := by decide +kernel
theorem c21_1_v0 : chkV1 21 (initPairStateFast 21) ck21_1 0 15 = true := by decide +kernel
theorem c21_1_v1 : chkV1 21 (initPairStateFast 21) ck21_1 15 3 = true := by decide +kernel
theorem c21_1_v2 : chkV1 21 (initPairStateFast 21) ck21_1 18 4 = true := by decide +kernel
theorem c21_1_0 : chkS 21 (initPairStateFast 21) ck21_1 0 2 = true := by decide +kernel
theorem c21_1_1 : chkS 21 (initPairStateFast 21) ck21_1 2 1 = true := by decide +kernel
theorem c21_1_2 : chkS 21 (initPairStateFast 21) ck21_1 3 1 = true := by decide +kernel
theorem c21_1_3 : chkS 21 (initPairStateFast 21) ck21_1 4 1 = true := by decide +kernel
theorem c21_1_4 : chkS 21 (initPairStateFast 21) ck21_1 5 1 = true := by decide +kernel
theorem c21_1_5 : chkS 21 (initPairStateFast 21) ck21_1 6 1 = true := by decide +kernel
theorem c21_1_6 : chkS 21 (initPairStateFast 21) ck21_1 7 1 = true := by decide +kernel
theorem c21_1_7 : chkS 21 (initPairStateFast 21) ck21_1 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
