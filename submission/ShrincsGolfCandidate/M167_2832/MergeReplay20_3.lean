import ShrincsGolfCandidate.M167_2832.MergeReplayDataE
import ShrincsGolfCandidate.M167_2832.MergeReplayDataF

/-! # Kernel checks of the pair recursion (`MergeReplay20_3.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c20_3_s : chkVs 20 (unpackCkpt 20 ck20_2) ck20_3 = true := by decide +kernel
theorem c20_3_v0 : chkV1 20 (unpackCkpt 20 ck20_2) ck20_3 0 15 = true := by decide +kernel
theorem c20_3_v1 : chkV1 20 (unpackCkpt 20 ck20_2) ck20_3 15 3 = true := by decide +kernel
theorem c20_3_v2 : chkV1 20 (unpackCkpt 20 ck20_2) ck20_3 18 3 = true := by decide +kernel
theorem c20_3_0 : chkS 20 (unpackCkpt 20 ck20_2) ck20_3 0 2 = true := by decide +kernel
theorem c20_3_1 : chkS 20 (unpackCkpt 20 ck20_2) ck20_3 2 1 = true := by decide +kernel
theorem c20_3_2 : chkS 20 (unpackCkpt 20 ck20_2) ck20_3 3 1 = true := by decide +kernel
theorem c20_3_3 : chkS 20 (unpackCkpt 20 ck20_2) ck20_3 4 1 = true := by decide +kernel
theorem c20_3_4 : chkS 20 (unpackCkpt 20 ck20_2) ck20_3 5 1 = true := by decide +kernel
theorem c20_3_5 : chkS 20 (unpackCkpt 20 ck20_2) ck20_3 6 1 = true := by decide +kernel
theorem c20_3_6 : chkS 20 (unpackCkpt 20 ck20_2) ck20_3 7 1 = true := by decide +kernel
theorem c20_3_7 : chkS 20 (unpackCkpt 20 ck20_2) ck20_3 8 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
