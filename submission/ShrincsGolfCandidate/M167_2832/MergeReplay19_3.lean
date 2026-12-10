import ShrincsGolfCandidate.M167_2832.MergeReplayDataD
import ShrincsGolfCandidate.M167_2832.MergeReplayDataE

/-! # Kernel checks of the pair recursion (`MergeReplay19_3.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c19_3_s : chkVs 19 (unpackCkpt 19 ck19_2) ck19_3 = true := by decide +kernel
theorem c19_3_v0 : chkV1 19 (unpackCkpt 19 ck19_2) ck19_3 0 15 = true := by decide +kernel
theorem c19_3_v1 : chkV1 19 (unpackCkpt 19 ck19_2) ck19_3 15 3 = true := by decide +kernel
theorem c19_3_v2 : chkV1 19 (unpackCkpt 19 ck19_2) ck19_3 18 2 = true := by decide +kernel
theorem c19_3_0 : chkS 19 (unpackCkpt 19 ck19_2) ck19_3 0 2 = true := by decide +kernel
theorem c19_3_1 : chkS 19 (unpackCkpt 19 ck19_2) ck19_3 2 1 = true := by decide +kernel
theorem c19_3_2 : chkS 19 (unpackCkpt 19 ck19_2) ck19_3 3 1 = true := by decide +kernel
theorem c19_3_3 : chkS 19 (unpackCkpt 19 ck19_2) ck19_3 4 1 = true := by decide +kernel
theorem c19_3_4 : chkS 19 (unpackCkpt 19 ck19_2) ck19_3 5 1 = true := by decide +kernel
theorem c19_3_5 : chkS 19 (unpackCkpt 19 ck19_2) ck19_3 6 1 = true := by decide +kernel
theorem c19_3_6 : chkS 19 (unpackCkpt 19 ck19_2) ck19_3 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
