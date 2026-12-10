import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMi

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chk_M_04_aux :
    checkFromT false 0 4
      (evalDs0Nat pfGridMLit 7 8 8 5 2048 cwsMLit 0 4 2)
      (evalDs1Nat pfGridMLit 7 8 8 5 2048 cwsMByE0Lit 0 4 2)
      t2_M_04_lit t3_M_04_lit = true := by decide +kernel

theorem check_M_04 : checkV1V2Nat false 0 4 = true := by
  unfold checkV1V2Nat; simp only [↓reduceIte, Bool.false_eq_true, Nat.reduceSub]
  rw [(Prod.mk.inj t23_M_04_ok).1, (Prod.mk.inj t23_M_04_ok).2]
  exact chk_M_04_aux

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
