import ShrincsGolfCandidate.Bgs4.TopCacheRowsCost
import ShrincsGolfCandidate.Bgs4.CarryCircuit
import ShrincsGolfCandidate.Bgs4.CarryOracle

namespace ShrincsGolfCandidate.Bgs4.CarryCacheCircuit

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Security.Circuit

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

/-- The cache's two reduced height-eight values are exactly the initially
fixed pair of the planted circuit, including the secret padded leaves. -/
theorem halves_eq {h : Hash} {seed : BitVec 128} {v : CircuitVals}
    (hag : AgreesOnCircuit h seed v) :
    TopCache.halves (evalWithAnswerFn h (TopCacheScheme.buildTopRowsM seed)) = CarryCircuit.topPair v := by
  funext b
  unfold TopCache.halves
  rw [TopCacheScheme.buildTopRows_correct h seed 8 (if b then 1 else 0)
    (by decide) (by cases b <;> decide)]
  have hn := (eval_treehashM_ht_honest hag ⟨3, by decide⟩ ⟨0, by decide⟩ none none
    (by trivial) 8 (by decide) (if b then 1 else 0) (by cases b <;> decide)).1
  rw [hn]
  cases b <;> rfl

/-- The H_MSG change of coordinates leaves all cached tree values unchanged. -/
theorem correct_twist (nodes : HMsgCarry.TopPair) {h : Hash} {seed : BitVec 128} {cache : TopCache.Table}
    (hc : TopCacheScheme.Correct h seed cache) :
    TopCacheScheme.Correct (CarryOracle.twistHash nodes h) seed cache := by
  intro level index hl hi
  rw [CarryOracle.eval_t01 nodes h _ (Budgets.onlyQueries_treehashM _ _ _ _ _ _ _)]
  exact hc level index hl hi

end ShrincsGolfCandidate.Bgs4.CarryCacheCircuit
