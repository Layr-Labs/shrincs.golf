import ShrincsGolfCandidate.M167_2832.MergeReplayDataE

/-! # Kernel checks of the pair recursion (`MergeReplay19_6.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c19_6_s : chkVs 19 (unpackCkpt 19 ck19_5) ck19_6 = true := by decide +kernel
theorem c19_6_v0 : chkV1 19 (unpackCkpt 19 ck19_5) ck19_6 0 15 = true := by decide +kernel
theorem c19_6_v1 : chkV1 19 (unpackCkpt 19 ck19_5) ck19_6 15 3 = true := by decide +kernel
theorem c19_6_v2 : chkV1 19 (unpackCkpt 19 ck19_5) ck19_6 18 2 = true := by decide +kernel
theorem c19_6_0 : chkS 19 (unpackCkpt 19 ck19_5) ck19_6 0 2 = true := by decide +kernel
theorem c19_6_1 : chkS 19 (unpackCkpt 19 ck19_5) ck19_6 2 1 = true := by decide +kernel
theorem c19_6_2 : chkS 19 (unpackCkpt 19 ck19_5) ck19_6 3 1 = true := by decide +kernel
theorem c19_6_3 : chkS 19 (unpackCkpt 19 ck19_5) ck19_6 4 1 = true := by decide +kernel
theorem c19_6_4 : chkS 19 (unpackCkpt 19 ck19_5) ck19_6 5 1 = true := by decide +kernel
theorem c19_6_5 : chkS 19 (unpackCkpt 19 ck19_5) ck19_6 6 1 = true := by decide +kernel
theorem c19_6_6 : chkS 19 (unpackCkpt 19 ck19_5) ck19_6 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
