import ShrincsGolfCandidate.M167_2832.MergeReplayDataE

/-! # Kernel checks of the pair recursion (`MergeReplay19_5.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c19_5_s : chkVs 19 (unpackCkpt 19 ck19_4) ck19_5 = true := by decide +kernel
theorem c19_5_v0 : chkV1 19 (unpackCkpt 19 ck19_4) ck19_5 0 15 = true := by decide +kernel
theorem c19_5_v1 : chkV1 19 (unpackCkpt 19 ck19_4) ck19_5 15 3 = true := by decide +kernel
theorem c19_5_v2 : chkV1 19 (unpackCkpt 19 ck19_4) ck19_5 18 2 = true := by decide +kernel
theorem c19_5_0 : chkS 19 (unpackCkpt 19 ck19_4) ck19_5 0 2 = true := by decide +kernel
theorem c19_5_1 : chkS 19 (unpackCkpt 19 ck19_4) ck19_5 2 1 = true := by decide +kernel
theorem c19_5_2 : chkS 19 (unpackCkpt 19 ck19_4) ck19_5 3 1 = true := by decide +kernel
theorem c19_5_3 : chkS 19 (unpackCkpt 19 ck19_4) ck19_5 4 1 = true := by decide +kernel
theorem c19_5_4 : chkS 19 (unpackCkpt 19 ck19_4) ck19_5 5 1 = true := by decide +kernel
theorem c19_5_5 : chkS 19 (unpackCkpt 19 ck19_4) ck19_5 6 1 = true := by decide +kernel
theorem c19_5_6 : chkS 19 (unpackCkpt 19 ck19_4) ck19_5 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
