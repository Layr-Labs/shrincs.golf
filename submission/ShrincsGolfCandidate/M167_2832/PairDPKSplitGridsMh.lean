import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMg

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chk_M_03_aux :
    checkFromT false 0 3
      (evalDs0Nat pfGridMLit 7 8 8 5 2048 cwsMLit 0 3 3)
      (evalDs1Nat pfGridMLit 7 8 8 5 2048 cwsMByE0Lit 0 3 3)
      t2_M_03_lit t3_M_03_lit = true := by decide +kernel

theorem check_M_03 : checkV1V2Nat false 0 3 = true := by
  unfold checkV1V2Nat; simp only [↓reduceIte, Bool.false_eq_true, Nat.reduceSub]
  rw [(Prod.mk.inj t23_M_03_ok).1, (Prod.mk.inj t23_M_03_ok).2]
  exact chk_M_03_aux

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
