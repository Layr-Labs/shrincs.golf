import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay8_5.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c8_5 : chkCkpt 8 (iterMidOpt 8 4 (initPairStateFast 8)) ck8_5 = true := by decide +kernel
theorem c8_10 : chkCkpt 8 (iterMidOpt 8 4 (unpackCkpt 8 ck8_5)) ck8_10 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
