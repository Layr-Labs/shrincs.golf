import ShrincsGolfCandidate.M167_2832.MergeReplayDataE

/-! # Kernel checks of the pair recursion (`MergeReplay19_7.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c19_7_s : chkVs 19 (unpackCkpt 19 ck19_6) ck19_7 = true := by decide +kernel
theorem c19_7_v0 : chkV1 19 (unpackCkpt 19 ck19_6) ck19_7 0 15 = true := by decide +kernel
theorem c19_7_v1 : chkV1 19 (unpackCkpt 19 ck19_6) ck19_7 15 3 = true := by decide +kernel
theorem c19_7_v2 : chkV1 19 (unpackCkpt 19 ck19_6) ck19_7 18 2 = true := by decide +kernel
theorem c19_7_0 : chkS 19 (unpackCkpt 19 ck19_6) ck19_7 0 2 = true := by decide +kernel
theorem c19_7_1 : chkS 19 (unpackCkpt 19 ck19_6) ck19_7 2 1 = true := by decide +kernel
theorem c19_7_2 : chkS 19 (unpackCkpt 19 ck19_6) ck19_7 3 1 = true := by decide +kernel
theorem c19_7_3 : chkS 19 (unpackCkpt 19 ck19_6) ck19_7 4 1 = true := by decide +kernel
theorem c19_7_4 : chkS 19 (unpackCkpt 19 ck19_6) ck19_7 5 1 = true := by decide +kernel
theorem c19_7_5 : chkS 19 (unpackCkpt 19 ck19_6) ck19_7 6 1 = true := by decide +kernel
theorem c19_7_6 : chkS 19 (unpackCkpt 19 ck19_6) ck19_7 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
