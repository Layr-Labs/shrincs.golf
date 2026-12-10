import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay12_6.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c12_6 : chkCkpt 12 (iterMidOpt 12 0 (unpackCkpt 12 ck12_5)) ck12_6 = true := by decide +kernel
theorem c12_7 : chkCkpt 12 (iterMidOpt 12 0 (unpackCkpt 12 ck12_6)) ck12_7 = true := by decide +kernel
theorem c12_8 : chkCkpt 12 (iterMidOpt 12 0 (unpackCkpt 12 ck12_7)) ck12_8 = true := by decide +kernel
theorem c12_9 : chkCkpt 12 (iterMidOpt 12 0 (unpackCkpt 12 ck12_8)) ck12_9 = true := by decide +kernel
theorem c12_10 : chkCkpt 12 (iterMidOpt 12 0 (unpackCkpt 12 ck12_9)) ck12_10 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
