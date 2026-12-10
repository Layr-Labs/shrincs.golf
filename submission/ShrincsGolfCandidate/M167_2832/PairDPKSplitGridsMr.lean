import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMq

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem check_M_22 : checkV1V2Nat false 2 2 = true := by decide +kernel
theorem check_M_23 : checkV1V2Nat false 2 3 = true := by decide +kernel
theorem check_M_24 : checkV1V2Nat false 2 4 = true := by decide +kernel
theorem check_M_33 : checkV1V2Nat false 3 3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
