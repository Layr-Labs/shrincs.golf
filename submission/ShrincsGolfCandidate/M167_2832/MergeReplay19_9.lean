import ShrincsGolfCandidate.M167_2832.MergeReplayDataE

/-! # Kernel checks of the pair recursion (`MergeReplay19_9.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c19_9_s : chkVs 19 (unpackCkpt 19 ck19_8) ck19_9 = true := by decide +kernel
theorem c19_9_v0 : chkV1 19 (unpackCkpt 19 ck19_8) ck19_9 0 15 = true := by decide +kernel
theorem c19_9_v1 : chkV1 19 (unpackCkpt 19 ck19_8) ck19_9 15 3 = true := by decide +kernel
theorem c19_9_v2 : chkV1 19 (unpackCkpt 19 ck19_8) ck19_9 18 2 = true := by decide +kernel
theorem c19_9_0 : chkS 19 (unpackCkpt 19 ck19_8) ck19_9 0 2 = true := by decide +kernel
theorem c19_9_1 : chkS 19 (unpackCkpt 19 ck19_8) ck19_9 2 1 = true := by decide +kernel
theorem c19_9_2 : chkS 19 (unpackCkpt 19 ck19_8) ck19_9 3 1 = true := by decide +kernel
theorem c19_9_3 : chkS 19 (unpackCkpt 19 ck19_8) ck19_9 4 1 = true := by decide +kernel
theorem c19_9_4 : chkS 19 (unpackCkpt 19 ck19_8) ck19_9 5 1 = true := by decide +kernel
theorem c19_9_5 : chkS 19 (unpackCkpt 19 ck19_8) ck19_9 6 1 = true := by decide +kernel
theorem c19_9_6 : chkS 19 (unpackCkpt 19 ck19_8) ck19_9 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
