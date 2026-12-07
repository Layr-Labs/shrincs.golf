import ShrincsGolfCandidate.M167_2832.PairDPLocalABGridsBase

namespace ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids
  (listGet pfGrid0Lit pfGridMLit mtGrid0Lit mtGridMLit indGrid4)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s14_1_M_ok :
    (List.range 4).all (fun bd =>
      (List.range 16).all (fun mask =>
        decide (sumGrid4AB pfGridMLit 8 9 9 5 bd mask (indGrid4 7 8 8 4 10) = listGet [] (listGet [] s14_1_MTbl bd) mask))) = true := by
  decide +kernel

theorem loc1AB256_cert_M : checkLocABAll false false = true := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPLocalABGrids
