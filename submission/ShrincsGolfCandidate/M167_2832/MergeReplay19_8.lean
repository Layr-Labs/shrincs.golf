import ShrincsGolfCandidate.M167_2832.MergeReplayDataE

/-! # Kernel checks of the pair recursion (`MergeReplay19_8.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c19_8_s : chkVs 19 (unpackCkpt 19 ck19_7) ck19_8 = true := by decide +kernel
theorem c19_8_v0 : chkV1 19 (unpackCkpt 19 ck19_7) ck19_8 0 15 = true := by decide +kernel
theorem c19_8_v1 : chkV1 19 (unpackCkpt 19 ck19_7) ck19_8 15 3 = true := by decide +kernel
theorem c19_8_v2 : chkV1 19 (unpackCkpt 19 ck19_7) ck19_8 18 2 = true := by decide +kernel
theorem c19_8_0 : chkS 19 (unpackCkpt 19 ck19_7) ck19_8 0 2 = true := by decide +kernel
theorem c19_8_1 : chkS 19 (unpackCkpt 19 ck19_7) ck19_8 2 1 = true := by decide +kernel
theorem c19_8_2 : chkS 19 (unpackCkpt 19 ck19_7) ck19_8 3 1 = true := by decide +kernel
theorem c19_8_3 : chkS 19 (unpackCkpt 19 ck19_7) ck19_8 4 1 = true := by decide +kernel
theorem c19_8_4 : chkS 19 (unpackCkpt 19 ck19_7) ck19_8 5 1 = true := by decide +kernel
theorem c19_8_5 : chkS 19 (unpackCkpt 19 ck19_7) ck19_8 6 1 = true := by decide +kernel
theorem c19_8_6 : chkS 19 (unpackCkpt 19 ck19_7) ck19_8 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
