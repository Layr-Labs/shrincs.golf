import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1d

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem tvL2_l1_s5 : tvL2L1Step p1TblL [-13303, 107452103, 641248905149, 866579531297471, 872328204501493397, 773849225756257085063] 5 = [2, 189838580, 666128284472, 872547812730296, 873677165687581232, 774149769740092309400] := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
