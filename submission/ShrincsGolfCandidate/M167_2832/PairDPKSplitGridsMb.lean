import ShrincsGolfCandidate.M167_2832.PairDPKSplitGridsMa

namespace ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids

open ShrincsGolfCandidate.M167_2832.PairDPLocalGrids

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem chk_M_00_aux :
    checkFromT false 0 0
      (evalDs0Nat pfGridMLit 7 8 8 5 2048 cwsMLit 0 0 6)
      (evalDs1Nat pfGridMLit 7 8 8 5 2048 cwsMByE0Lit 0 0 6)
      t2_M_00_lit t3_M_00_lit = true := by decide +kernel

theorem check_M_00 : checkV1V2Nat false 0 0 = true := by
  unfold checkV1V2Nat; simp only [↓reduceIte, Bool.false_eq_true, Nat.reduceSub]
  rw [(Prod.mk.inj t23_M_00_ok).1, (Prod.mk.inj t23_M_00_ok).2]
  exact chk_M_00_aux

end ShrincsGolfCandidate.M167_2832.PairDPKSplitGrids
