import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay9_4.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c9_4 : chkCkpt 9 (iterMidOpt 9 3 (initPairStateFast 9)) ck9_4 = true := by decide +kernel
theorem c9_7 : chkCkpt 9 (iterMidOpt 9 2 (unpackCkpt 9 ck9_4)) ck9_7 = true := by decide +kernel
theorem c9_10 : chkCkpt 9 (iterMidOpt 9 2 (unpackCkpt 9 ck9_7)) ck9_10 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
