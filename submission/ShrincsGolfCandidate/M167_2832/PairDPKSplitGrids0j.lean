import ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids0i

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chk_0_04_aux :
    checkFromT true 0 4
      (evalDs0Nat pfGrid0Lit 7 9 10 10 512 cws0Lit 0 4 2)
      (evalDs1Nat pfGrid0Lit 7 9 10 10 512 cws0ByE0Lit 0 4 2)
      t2_0_04_lit t3_0_04_lit = true := by decide +kernel

theorem check_0_04 : checkV1V2Nat true 0 4 = true := by
  unfold checkV1V2Nat; simp only [↓reduceIte, Bool.false_eq_true, Nat.reduceSub]
  rw [(Prod.mk.inj t23_0_04_ok).1, (Prod.mk.inj t23_0_04_ok).2]
  exact chk_0_04_aux

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
