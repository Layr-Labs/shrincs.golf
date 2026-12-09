import ShrincsGolfCandidate.M167_2832.MergeReplayDataD

/-! # Kernel checks of the pair recursion (`MergeReplay19_1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c19_1_s : chkVs 19 (initPairStateFast 19) ck19_1 = true := by decide +kernel
theorem c19_1_v0 : chkV1 19 (initPairStateFast 19) ck19_1 0 15 = true := by decide +kernel
theorem c19_1_v1 : chkV1 19 (initPairStateFast 19) ck19_1 15 3 = true := by decide +kernel
theorem c19_1_v2 : chkV1 19 (initPairStateFast 19) ck19_1 18 2 = true := by decide +kernel
theorem c19_1_0 : chkS 19 (initPairStateFast 19) ck19_1 0 2 = true := by decide +kernel
theorem c19_1_1 : chkS 19 (initPairStateFast 19) ck19_1 2 1 = true := by decide +kernel
theorem c19_1_2 : chkS 19 (initPairStateFast 19) ck19_1 3 1 = true := by decide +kernel
theorem c19_1_3 : chkS 19 (initPairStateFast 19) ck19_1 4 1 = true := by decide +kernel
theorem c19_1_4 : chkS 19 (initPairStateFast 19) ck19_1 5 1 = true := by decide +kernel
theorem c19_1_5 : chkS 19 (initPairStateFast 19) ck19_1 6 1 = true := by decide +kernel
theorem c19_1_6 : chkS 19 (initPairStateFast 19) ck19_1 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
