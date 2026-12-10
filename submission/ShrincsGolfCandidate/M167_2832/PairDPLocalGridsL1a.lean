import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsBase

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem tvL2_l1_s0 :
    tvL2L1Step p1TblL [0, 0, 0, 0, 0, 0] 0 = [1193984, 85160616960, 453929740937216, 1433863643574273024, 3791211154855203436544, 9197755697345045274670080] := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
