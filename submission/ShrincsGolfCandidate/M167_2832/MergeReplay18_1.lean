import ShrincsGolfCandidate.M167_2832.MergeReplayDataC
import ShrincsGolfCandidate.M167_2832.MergeReplayDataD

/-! # Kernel checks of the pair recursion (`MergeReplay18_1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem c18_1_s : chkVs 18 (initPairStateFast 18) ck18_1 = true := by decide +kernel
theorem c18_1_v0 : chkV1 18 (initPairStateFast 18) ck18_1 0 15 = true := by decide +kernel
theorem c18_1_v1 : chkV1 18 (initPairStateFast 18) ck18_1 15 4 = true := by decide +kernel
theorem c18_1_0 : chkS 18 (initPairStateFast 18) ck18_1 0 3 = true := by decide +kernel
theorem c18_1_1 : chkS 18 (initPairStateFast 18) ck18_1 3 1 = true := by decide +kernel
theorem c18_1_2 : chkS 18 (initPairStateFast 18) ck18_1 4 2 = true := by decide +kernel
theorem c18_1_3 : chkS 18 (initPairStateFast 18) ck18_1 6 1 = true := by decide +kernel
theorem c18_1_4 : chkS 18 (initPairStateFast 18) ck18_1 7 3 = true := by decide +kernel
theorem c18_2_s : chkVs 18 (unpackCkpt 18 ck18_1) ck18_2 = true := by decide +kernel
theorem c18_2_v0 : chkV1 18 (unpackCkpt 18 ck18_1) ck18_2 0 15 = true := by decide +kernel
theorem c18_2_v1 : chkV1 18 (unpackCkpt 18 ck18_1) ck18_2 15 4 = true := by decide +kernel
theorem c18_2_0 : chkS 18 (unpackCkpt 18 ck18_1) ck18_2 0 3 = true := by decide +kernel
theorem c18_2_1 : chkS 18 (unpackCkpt 18 ck18_1) ck18_2 3 1 = true := by decide +kernel
theorem c18_2_2 : chkS 18 (unpackCkpt 18 ck18_1) ck18_2 4 2 = true := by decide +kernel
theorem c18_2_3 : chkS 18 (unpackCkpt 18 ck18_1) ck18_2 6 1 = true := by decide +kernel
theorem c18_2_4 : chkS 18 (unpackCkpt 18 ck18_1) ck18_2 7 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
