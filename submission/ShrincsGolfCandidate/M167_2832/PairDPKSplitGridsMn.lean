import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMm

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chk_M_06_aux :
    checkFromT false 0 6
      (evalDs0Nat pfGridMLit 7 8 8 5 2048 cwsMLit 0 6 0)
      (evalDs1Nat pfGridMLit 7 8 8 5 2048 cwsMByE0Lit 0 6 0)
      t2_M_06_lit t3_M_06_lit = true := by decide +kernel

theorem check_M_06 : checkV1V2Nat false 0 6 = true := by
  unfold checkV1V2Nat; simp only [↓reduceIte, Bool.false_eq_true, Nat.reduceSub]
  rw [(Prod.mk.inj t23_M_06_ok).1, (Prod.mk.inj t23_M_06_ok).2]
  exact chk_M_06_aux

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
