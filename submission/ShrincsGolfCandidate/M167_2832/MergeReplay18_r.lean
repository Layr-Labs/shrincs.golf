import ShrincsGolfCandidate.M167_2832.MergeReplayDataD

/-! # Kernel checks of the pair recursion (`MergeReplay18_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s18 : (step0SameOpt 18 (unpackCkpt 18 ck18_10) == 0x52b801f9f89512e7b233b803d9537c78dc5fb7190000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d18_0 : (step0DiffSliceOpt 18 (unpackCkpt 18 ck18_10) 0 3 == 0x4b069bb6faf3be422fd63617f4ec0c13e780ca0000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d18_1 : (step0DiffSliceOpt 18 (unpackCkpt 18 ck18_10) 3 2 == 0x4071c88b89389116185b3ca5ebe3df035e4ea80000000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d18_2 : (step0DiffSliceOpt 18 (unpackCkpt 18 ck18_10) 5 5 == 0x774662fd65c957ac0550010436b41dee74600000000000000000000000000000000000000000000000) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
