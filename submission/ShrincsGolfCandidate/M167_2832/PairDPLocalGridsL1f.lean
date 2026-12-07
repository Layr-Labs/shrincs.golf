import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1e

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem tvL2_l1_s67 :
    tvL2L1Step p1TblL (tvL2L1Step p1TblL [2, 189838580, 666128284472, 872547812730296, 873677165687581232, 774149769740092309400] 6) 7 = [2, 189838580, 666128284472, 872547812730296, 873677165687581232, 774149769740092309400] := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
