import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay13_6.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c13_6 : chkCkpt 13 (unpackCkpt 13 ck13_5) ck13_6 = true := by decide +kernel
theorem c13_7 : chkCkpt 13 (unpackCkpt 13 ck13_6) ck13_7 = true := by decide +kernel
theorem c13_8 : chkCkpt 13 (unpackCkpt 13 ck13_7) ck13_8 = true := by decide +kernel
theorem c13_9 : chkCkpt 13 (unpackCkpt 13 ck13_8) ck13_9 = true := by decide +kernel
theorem c13_10 : chkCkpt 13 (unpackCkpt 13 ck13_9) ck13_10 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
