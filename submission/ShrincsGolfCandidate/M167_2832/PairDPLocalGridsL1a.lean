import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsBase

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem tvL2_l1_s0 :
    tvL2L1Step p1TblL [0, 0, 0, 0, 0, 0] 0 = [1754112, 90606964736, 466676434728960, 1459962368400717824, 3843288468043116828672, 9300963620407466803890176] := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
