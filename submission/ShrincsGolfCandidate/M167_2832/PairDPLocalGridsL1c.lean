import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1b

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem tvL2_l1_s23 :
    tvL2L1Step p1TblL (tvL2L1Step p1TblL [16067, 1020719977, 1877751668309, 1992014816565253, 1760265079923846797, 1425647230015176108037] 2) 3 = [16067, 1020719977, 1877751668309, 1992014816565253, 1760265079923846797, 1425647230015176108037] := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
