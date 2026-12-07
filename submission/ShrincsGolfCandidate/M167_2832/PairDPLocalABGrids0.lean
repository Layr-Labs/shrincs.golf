import ShrincsGolfCandidate.M167_2832.PairDPLocalABGridsBase

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
  (listGet pfGrid0Lit pfGridMLit mtGrid0Lit mtGridMLit indGrid4)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s14_1_0_ok :
    (List.range 4).all (fun bd =>
      (List.range 16).all (fun mask =>
        decide (sumGrid4AB pfGrid0Lit 8 10 11 11 bd mask (indGrid4 7 9 10 10 12) = listGet [] (listGet [] s14_1_0Tbl bd) mask))) = true := by
  decide +kernel

theorem loc1AB256_cert_0 : checkLocABAll true false = true := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids
