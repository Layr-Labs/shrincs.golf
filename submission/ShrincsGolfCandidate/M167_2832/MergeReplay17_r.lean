import ShrincsGolfCandidate.M167_2832.MergeReplayDataC

/-! # Kernel checks of the pair recursion (`MergeReplay17_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s17 : (step0SameOpt 17 (unpackCkpt 17 ck17_10) == 0x2388fc9ab516d253117f867c286cbc58828566800000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d17_0 : (step0DiffSliceOpt 17 (unpackCkpt 17 ck17_10) 0 4 == 0x321a24d98d53ab48c2eb5896f971618ce6fba00000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d17_1 : (step0DiffSliceOpt 17 (unpackCkpt 17 ck17_10) 4 5 == 0x2e13c0e5f14eaa5575751810287aa5a49ab400000000000000000000000000000000000000000000000) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
