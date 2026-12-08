import ShrincsGolfCandidate.M167_2832.MergeFast

/-! # Kernel checks of the pair recursion (`MergeReplay1.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem v1 : (runPairJ 1 == 1) = true := by decide +kernel
theorem v2 : (runPairJ 2 == 945850129759307) = true := by decide +kernel
theorem v3 : (runPairJ 3 == 17997017366563294) = true := by decide +kernel
theorem v4 : (runPairJ 4 == 186412708281692371) = true := by decide +kernel
theorem v5 : (runPairJ 5 == 1374935451158420207) = true := by decide +kernel
theorem v6 : (runPairJ 6 == 8047196567573037170) = true := by decide +kernel
theorem v7 : (runPairJ 7 == 39646031372850599464) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
