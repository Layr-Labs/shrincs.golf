import ShrincsGolfCandidate.M167_2832.MergeReplayDataB
import ShrincsGolfCandidate.M167_2832.MergeReplayDataC

/-! # Kernel checks of the pair recursion (`MergeReplay16_6.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c16_6_s : chkVs 16 (unpackCkpt 16 ck16_5) ck16_6 = true := by decide +kernel
theorem c16_6_v0 : chkV1 16 (unpackCkpt 16 ck16_5) ck16_6 0 17 = true := by decide +kernel
theorem c16_6_0 : chkS 16 (unpackCkpt 16 ck16_5) ck16_6 0 3 = true := by decide +kernel
theorem c16_6_1 : chkS 16 (unpackCkpt 16 ck16_5) ck16_6 3 2 = true := by decide +kernel
theorem c16_6_2 : chkS 16 (unpackCkpt 16 ck16_5) ck16_6 5 4 = true := by decide +kernel
theorem c16_7_s : chkVs 16 (unpackCkpt 16 ck16_6) ck16_7 = true := by decide +kernel
theorem c16_7_v0 : chkV1 16 (unpackCkpt 16 ck16_6) ck16_7 0 17 = true := by decide +kernel
theorem c16_7_0 : chkS 16 (unpackCkpt 16 ck16_6) ck16_7 0 3 = true := by decide +kernel
theorem c16_7_1 : chkS 16 (unpackCkpt 16 ck16_6) ck16_7 3 2 = true := by decide +kernel
theorem c16_7_2 : chkS 16 (unpackCkpt 16 ck16_6) ck16_7 5 4 = true := by decide +kernel
theorem c16_8_s : chkVs 16 (unpackCkpt 16 ck16_7) ck16_8 = true := by decide +kernel
theorem c16_8_v0 : chkV1 16 (unpackCkpt 16 ck16_7) ck16_8 0 17 = true := by decide +kernel
theorem c16_8_0 : chkS 16 (unpackCkpt 16 ck16_7) ck16_8 0 3 = true := by decide +kernel
theorem c16_8_1 : chkS 16 (unpackCkpt 16 ck16_7) ck16_8 3 2 = true := by decide +kernel
theorem c16_8_2 : chkS 16 (unpackCkpt 16 ck16_7) ck16_8 5 4 = true := by decide +kernel
theorem c16_9_s : chkVs 16 (unpackCkpt 16 ck16_8) ck16_9 = true := by decide +kernel
theorem c16_9_v0 : chkV1 16 (unpackCkpt 16 ck16_8) ck16_9 0 17 = true := by decide +kernel
theorem c16_9_0 : chkS 16 (unpackCkpt 16 ck16_8) ck16_9 0 3 = true := by decide +kernel
theorem c16_9_1 : chkS 16 (unpackCkpt 16 ck16_8) ck16_9 3 2 = true := by decide +kernel
theorem c16_9_2 : chkS 16 (unpackCkpt 16 ck16_8) ck16_9 5 4 = true := by decide +kernel
theorem c16_10_s : chkVs 16 (unpackCkpt 16 ck16_9) ck16_10 = true := by decide +kernel
theorem c16_10_v0 : chkV1 16 (unpackCkpt 16 ck16_9) ck16_10 0 17 = true := by decide +kernel
theorem c16_10_0 : chkS 16 (unpackCkpt 16 ck16_9) ck16_10 0 3 = true := by decide +kernel
theorem c16_10_1 : chkS 16 (unpackCkpt 16 ck16_9) ck16_10 3 2 = true := by decide +kernel
theorem c16_10_2 : chkS 16 (unpackCkpt 16 ck16_9) ck16_10 5 4 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
