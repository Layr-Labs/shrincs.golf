import ShrincsGolfCandidate.M167_2832.PairDPLocalGridsL1e

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem tvL2_l1_s67 :
    tvL2L1Step p1TblL (tvL2L1Step p1TblL [16, 9514895544, 152952186791224, 620524938258118968, 1874770393574867985016, 4986892403975033919447384] 6) 7 = [16, 9514895544, 152952186791224, 620524938258118968, 1874770393574867985016, 4986892403975033919447384] := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
