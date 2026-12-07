import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsBase

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem tvL2_l1_s0 :
    tvL2L1Step p1TblL [0, 0, 0, 0, 0, 0] 0 = [1150976, 81363110912, 446449924038656, 1420658688235387904, 3767580907994857865216, 9154209507637689891003392] := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
