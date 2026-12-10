import ShrincsGolfCandidate.M167_2832.MergeReplayDataE

/-! # Kernel checks of the pair recursion (`MergeReplay19_4.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c19_4_s : chkVs 19 (unpackCkpt 19 ck19_3) ck19_4 = true := by decide +kernel
theorem c19_4_v0 : chkV1 19 (unpackCkpt 19 ck19_3) ck19_4 0 15 = true := by decide +kernel
theorem c19_4_v1 : chkV1 19 (unpackCkpt 19 ck19_3) ck19_4 15 3 = true := by decide +kernel
theorem c19_4_v2 : chkV1 19 (unpackCkpt 19 ck19_3) ck19_4 18 2 = true := by decide +kernel
theorem c19_4_0 : chkS 19 (unpackCkpt 19 ck19_3) ck19_4 0 2 = true := by decide +kernel
theorem c19_4_1 : chkS 19 (unpackCkpt 19 ck19_3) ck19_4 2 1 = true := by decide +kernel
theorem c19_4_2 : chkS 19 (unpackCkpt 19 ck19_3) ck19_4 3 1 = true := by decide +kernel
theorem c19_4_3 : chkS 19 (unpackCkpt 19 ck19_3) ck19_4 4 1 = true := by decide +kernel
theorem c19_4_4 : chkS 19 (unpackCkpt 19 ck19_3) ck19_4 5 1 = true := by decide +kernel
theorem c19_4_5 : chkS 19 (unpackCkpt 19 ck19_3) ck19_4 6 1 = true := by decide +kernel
theorem c19_4_6 : chkS 19 (unpackCkpt 19 ck19_3) ck19_4 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
