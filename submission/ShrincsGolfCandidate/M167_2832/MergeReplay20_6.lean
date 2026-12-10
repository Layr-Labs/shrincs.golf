import ShrincsGolfCandidate.M167_2832.MergeReplayDataF

/-! # Kernel checks of the pair recursion (`MergeReplay20_6.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c20_6_s : chkVs 20 (unpackCkpt 20 ck20_5) ck20_6 = true := by decide +kernel
theorem c20_6_v0 : chkV1 20 (unpackCkpt 20 ck20_5) ck20_6 0 15 = true := by decide +kernel
theorem c20_6_v1 : chkV1 20 (unpackCkpt 20 ck20_5) ck20_6 15 3 = true := by decide +kernel
theorem c20_6_v2 : chkV1 20 (unpackCkpt 20 ck20_5) ck20_6 18 3 = true := by decide +kernel
theorem c20_6_0 : chkS 20 (unpackCkpt 20 ck20_5) ck20_6 0 2 = true := by decide +kernel
theorem c20_6_1 : chkS 20 (unpackCkpt 20 ck20_5) ck20_6 2 1 = true := by decide +kernel
theorem c20_6_2 : chkS 20 (unpackCkpt 20 ck20_5) ck20_6 3 1 = true := by decide +kernel
theorem c20_6_3 : chkS 20 (unpackCkpt 20 ck20_5) ck20_6 4 1 = true := by decide +kernel
theorem c20_6_4 : chkS 20 (unpackCkpt 20 ck20_5) ck20_6 5 1 = true := by decide +kernel
theorem c20_6_5 : chkS 20 (unpackCkpt 20 ck20_5) ck20_6 6 1 = true := by decide +kernel
theorem c20_6_6 : chkS 20 (unpackCkpt 20 ck20_5) ck20_6 7 1 = true := by decide +kernel
theorem c20_6_7 : chkS 20 (unpackCkpt 20 ck20_5) ck20_6 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
