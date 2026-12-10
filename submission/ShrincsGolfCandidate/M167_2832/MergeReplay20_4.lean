import ShrincsGolfCandidate.M167_2832.MergeReplayDataF

/-! # Kernel checks of the pair recursion (`MergeReplay20_4.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c20_4_s : chkVs 20 (unpackCkpt 20 ck20_3) ck20_4 = true := by decide +kernel
theorem c20_4_v0 : chkV1 20 (unpackCkpt 20 ck20_3) ck20_4 0 15 = true := by decide +kernel
theorem c20_4_v1 : chkV1 20 (unpackCkpt 20 ck20_3) ck20_4 15 3 = true := by decide +kernel
theorem c20_4_v2 : chkV1 20 (unpackCkpt 20 ck20_3) ck20_4 18 3 = true := by decide +kernel
theorem c20_4_0 : chkS 20 (unpackCkpt 20 ck20_3) ck20_4 0 2 = true := by decide +kernel
theorem c20_4_1 : chkS 20 (unpackCkpt 20 ck20_3) ck20_4 2 1 = true := by decide +kernel
theorem c20_4_2 : chkS 20 (unpackCkpt 20 ck20_3) ck20_4 3 1 = true := by decide +kernel
theorem c20_4_3 : chkS 20 (unpackCkpt 20 ck20_3) ck20_4 4 1 = true := by decide +kernel
theorem c20_4_4 : chkS 20 (unpackCkpt 20 ck20_3) ck20_4 5 1 = true := by decide +kernel
theorem c20_4_5 : chkS 20 (unpackCkpt 20 ck20_3) ck20_4 6 1 = true := by decide +kernel
theorem c20_4_6 : chkS 20 (unpackCkpt 20 ck20_3) ck20_4 7 1 = true := by decide +kernel
theorem c20_4_7 : chkS 20 (unpackCkpt 20 ck20_3) ck20_4 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
