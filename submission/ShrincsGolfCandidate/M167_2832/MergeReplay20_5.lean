import ShrincsGolfCandidate.M167_2832.MergeReplayDataF

/-! # Kernel checks of the pair recursion (`MergeReplay20_5.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c20_5_s : chkVs 20 (unpackCkpt 20 ck20_4) ck20_5 = true := by decide +kernel
theorem c20_5_v0 : chkV1 20 (unpackCkpt 20 ck20_4) ck20_5 0 15 = true := by decide +kernel
theorem c20_5_v1 : chkV1 20 (unpackCkpt 20 ck20_4) ck20_5 15 3 = true := by decide +kernel
theorem c20_5_v2 : chkV1 20 (unpackCkpt 20 ck20_4) ck20_5 18 3 = true := by decide +kernel
theorem c20_5_0 : chkS 20 (unpackCkpt 20 ck20_4) ck20_5 0 2 = true := by decide +kernel
theorem c20_5_1 : chkS 20 (unpackCkpt 20 ck20_4) ck20_5 2 1 = true := by decide +kernel
theorem c20_5_2 : chkS 20 (unpackCkpt 20 ck20_4) ck20_5 3 1 = true := by decide +kernel
theorem c20_5_3 : chkS 20 (unpackCkpt 20 ck20_4) ck20_5 4 1 = true := by decide +kernel
theorem c20_5_4 : chkS 20 (unpackCkpt 20 ck20_4) ck20_5 5 1 = true := by decide +kernel
theorem c20_5_5 : chkS 20 (unpackCkpt 20 ck20_4) ck20_5 6 1 = true := by decide +kernel
theorem c20_5_6 : chkS 20 (unpackCkpt 20 ck20_4) ck20_5 7 1 = true := by decide +kernel
theorem c20_5_7 : chkS 20 (unpackCkpt 20 ck20_4) ck20_5 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
