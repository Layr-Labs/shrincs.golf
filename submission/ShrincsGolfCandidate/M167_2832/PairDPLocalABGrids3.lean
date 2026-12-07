import ShrincsGolfCandidate.M167_2832.PairDPLocalABGridsBase

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem loc2AB256_cert_M : checkLoc2ABAll false = true := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids
