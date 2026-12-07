import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsBase

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem tvL2_l1_s0 : tvL2L1Step p1TblL [0, 0, 0, 0, 0, 0] 0 = [1118208, 81845365760, 447206858308608, 1421465969814115328, 3768142285205397654528, 9153857602737567864304640] := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
