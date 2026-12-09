import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay9_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s9 : (step0AndRootOpt 9 (unpackCkpt 9 ck9_10) == 658304950309264332003) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
