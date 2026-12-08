import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMp

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem check_M_13 : checkV1V2Nat false 1 3 = true := by decide +kernel
theorem check_M_14 : checkV1V2Nat false 1 4 = true := by decide +kernel
theorem check_M_15 : checkV1V2Nat false 1 5 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
