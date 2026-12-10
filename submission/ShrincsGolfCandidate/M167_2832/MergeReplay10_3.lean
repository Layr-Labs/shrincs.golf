import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay10_3.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c10_3 : chkCkpt 10 (iterMidOpt 10 2 (initPairStateFast 10)) ck10_3 = true := by decide +kernel
theorem c10_5 : chkCkpt 10 (iterMidOpt 10 1 (unpackCkpt 10 ck10_3)) ck10_5 = true := by decide +kernel
theorem c10_7 : chkCkpt 10 (iterMidOpt 10 1 (unpackCkpt 10 ck10_5)) ck10_7 = true := by decide +kernel
theorem c10_9 : chkCkpt 10 (iterMidOpt 10 1 (unpackCkpt 10 ck10_7)) ck10_9 = true := by decide +kernel
theorem c10_10 : chkCkpt 10 (iterMidOpt 10 0 (unpackCkpt 10 ck10_9)) ck10_10 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
