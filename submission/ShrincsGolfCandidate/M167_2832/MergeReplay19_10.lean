import ShrincsGolfCandidate.M167_2832.MergeReplayDataE

/-! # Kernel checks of the pair recursion (`MergeReplay19_10.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c19_10_s : chkVs 19 (unpackCkpt 19 ck19_9) ck19_10 = true := by decide +kernel
theorem c19_10_v0 : chkV1 19 (unpackCkpt 19 ck19_9) ck19_10 0 15 = true := by decide +kernel
theorem c19_10_v1 : chkV1 19 (unpackCkpt 19 ck19_9) ck19_10 15 3 = true := by decide +kernel
theorem c19_10_v2 : chkV1 19 (unpackCkpt 19 ck19_9) ck19_10 18 2 = true := by decide +kernel
theorem c19_10_0 : chkS 19 (unpackCkpt 19 ck19_9) ck19_10 0 2 = true := by decide +kernel
theorem c19_10_1 : chkS 19 (unpackCkpt 19 ck19_9) ck19_10 2 1 = true := by decide +kernel
theorem c19_10_2 : chkS 19 (unpackCkpt 19 ck19_9) ck19_10 3 1 = true := by decide +kernel
theorem c19_10_3 : chkS 19 (unpackCkpt 19 ck19_9) ck19_10 4 1 = true := by decide +kernel
theorem c19_10_4 : chkS 19 (unpackCkpt 19 ck19_9) ck19_10 5 1 = true := by decide +kernel
theorem c19_10_5 : chkS 19 (unpackCkpt 19 ck19_9) ck19_10 6 1 = true := by decide +kernel
theorem c19_10_6 : chkS 19 (unpackCkpt 19 ck19_9) ck19_10 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
