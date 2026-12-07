import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0c

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chk_0_01_aux :
    checkFromT true 0 1
      (evalDs0Nat pfGrid0Lit 8 10 11 11 402 cws0Lit 0 1 5)
      (evalDs1Nat pfGrid0Lit 8 10 11 11 402 cws0ByE0Lit 0 1 5)
      t2_0_01_lit t3_0_01_lit = true := by decide +kernel

theorem check_0_01 : checkV1V2Nat true 0 1 = true := by
  change checkFromT true 0 1
    (evalDs0Nat pfGrid0Lit 8 10 11 11 402 cws0Lit 0 1 5)
    (evalDs1Nat pfGrid0Lit 8 10 11 11 402 cws0ByE0Lit 0 1 5)
    (evalDs2Nat pfGrid0Lit 8 10 11 11 12 402 0 1 5)
    (evalDs3Nat pfGrid0Lit 8 10 11 11 402 0 1 5) = true
  rw [(Prod.mk.inj t23_0_01_ok).1, (Prod.mk.inj t23_0_01_ok).2]
  exact chk_0_01_aux

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
