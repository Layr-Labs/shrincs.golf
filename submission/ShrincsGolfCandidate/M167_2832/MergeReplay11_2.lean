import ShrincsGolfCandidate.M167_2832.MergeReplayDataA

/-! # Kernel checks of the pair recursion (`MergeReplay11_2.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c11_2 : chkCkpt 11 (iterMidOpt 11 1 (initPairStateFast 11)) ck11_2 = true := by decide +kernel
theorem c11_4 : chkCkpt 11 (iterMidOpt 11 1 (unpackCkpt 11 ck11_2)) ck11_4 = true := by decide +kernel
theorem c11_6 : chkCkpt 11 (iterMidOpt 11 1 (unpackCkpt 11 ck11_4)) ck11_6 = true := by decide +kernel
theorem c11_8 : chkCkpt 11 (iterMidOpt 11 1 (unpackCkpt 11 ck11_6)) ck11_8 = true := by decide +kernel
theorem c11_10 : chkCkpt 11 (iterMidOpt 11 1 (unpackCkpt 11 ck11_8)) ck11_10 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
