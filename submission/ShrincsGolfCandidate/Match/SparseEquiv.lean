import ShrincsGolfCandidate.Match.SparseCorrect

/-! # The entire layer output agrees with recomputation for the same oracle. -/

namespace ShrincsGolfCandidate.S2769.Corr

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769.Scheme

attribute [local irreducible] evalWithAnswerFn Sparse.treeM Sparse.openM htTreeM htLeafM coefsM

theorem eval_signTopM (h : Hash) (seed : BitVec 128) (nds : List Node) (pair : VT × VT)
    (p : HTPos) (hlf : p.leafAt 3 < htN 3) (ds : List Nat) (hd : ∀ c, ds.getD c 0 ≤ htW 3 - 1) :
    evalWithAnswerFn h (signTopM seed ⟨nds, pair, cache3 h seed⟩ p ds) =
    evalWithAnswerFn h (do
      let co ← coefsM seed 3 0 (p.leafAt 3 / 12)
      let x ← htLeafM 3 0 (p.leafAt 3) co ds
      let path := authPath 3 (p.leafAt 3) nds pair
      pure (⟨0, path.2, x.2, path.1, (0, 0)⟩ : LayerOut)) := by
  have e := eval_leaf h seed 3 0 (p.leafAt 3) hd
  rw [coef] at e
  simp only [signTopM, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_openM h seed _ hlf, e]

end ShrincsGolfCandidate.S2769.Corr
