import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMe

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chk_M_02_aux :
    checkFromT false 0 2
      (evalDs0Nat pfGridMLit 7 8 8 5 2048 cwsMLit 0 2 4)
      (evalDs1Nat pfGridMLit 7 8 8 5 2048 cwsMByE0Lit 0 2 4)
      t2_M_02_lit t3_M_02_lit = true := by decide +kernel

theorem check_M_02 : checkV1V2Nat false 0 2 = true := by
  unfold checkV1V2Nat; simp only [↓reduceIte, Bool.false_eq_true, Nat.reduceSub]
  rw [(Prod.mk.inj t23_M_02_ok).1, (Prod.mk.inj t23_M_02_ok).2]
  exact chk_M_02_aux

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
