import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay13_1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c13_1 : chkCkpt 13 (initPairStateFast 13) ck13_1 = true := by decide +kernel
theorem c13_2 : chkCkpt 13 (unpackCkpt 13 ck13_1) ck13_2 = true := by decide +kernel
theorem c13_3 : chkCkpt 13 (unpackCkpt 13 ck13_2) ck13_3 = true := by decide +kernel
theorem c13_4 : chkCkpt 13 (unpackCkpt 13 ck13_3) ck13_4 = true := by decide +kernel
theorem c13_5 : chkCkpt 13 (unpackCkpt 13 ck13_4) ck13_5 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
