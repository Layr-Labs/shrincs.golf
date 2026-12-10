import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay12_1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c12_1 : chkCkpt 12 (iterMidOpt 12 0 (initPairStateFast 12)) ck12_1 = true := by decide +kernel
theorem c12_2 : chkCkpt 12 (iterMidOpt 12 0 (unpackCkpt 12 ck12_1)) ck12_2 = true := by decide +kernel
theorem c12_3 : chkCkpt 12 (iterMidOpt 12 0 (unpackCkpt 12 ck12_2)) ck12_3 = true := by decide +kernel
theorem c12_4 : chkCkpt 12 (iterMidOpt 12 0 (unpackCkpt 12 ck12_3)) ck12_4 = true := by decide +kernel
theorem c12_5 : chkCkpt 12 (iterMidOpt 12 0 (unpackCkpt 12 ck12_4)) ck12_5 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
