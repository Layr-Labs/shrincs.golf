import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay10_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s10 : (step0AndRootOpt 10 (unpackCkpt 10 ck10_10) == 2318561064145358134364) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
