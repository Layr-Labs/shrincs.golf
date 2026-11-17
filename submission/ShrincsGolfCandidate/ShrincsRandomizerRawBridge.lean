import ShrincsGolfCandidate.ShrincsRandomizerCoupling

/-!
# The merged randomizer interface is one shared raw oracle

This simulation uses the contract's `HashSpec.randomOracle` without modifying
it. The cache relation identifies split-interface entries exactly when their
encoded raw requests agree. It covers arbitrary adaptive programs, repeated
messages, pre-existing cache entries satisfying the relation, and free coins.
-/

namespace ShrincsGolfCandidate.ShrincsRandomizerRawBridge

open ShrincsGolf OracleComp OracleSpec
open ShrincsRandomizerEncoding ShrincsRandomizerCoupling

set_option backward.isDefEq.respectTransparency false

noncomputable def raw (key : BitVec 128) :
    QueryImpl SplitWorld (StateT (QueryCache HashSpec) ProbComp)
  | .inl coin => fun cache => do
      let answer ← query (spec := unifSpec) coin
      pure (answer, cache)
  | .inr input => HashSpec.randomOracle (wire key input)

def Related (key : BitVec 128) (rawCache : QueryCache HashSpec) (splitCache : Cache) : Prop :=
  ∀ input, rawCache (wire key input) = splitCache (canonicalize key input)

theorem related_empty (key : BitVec 128) : Related key ∅ ∅ := fun _ => rfl

theorem related_update (key : BitVec 128) (rawCache : QueryCache HashSpec)
    (splitCache : Cache) (h : Related key rawCache splitCache)
    (input : Input) (answer : BitVec 256) :
    Related key (rawCache.cacheQuery (wire key input) answer)
      (splitCache.cacheQuery (canonicalize key input) answer) := by
  intro other
  by_cases he : canonicalize key other = canonicalize key input
  · have hw := (canonicalize_eq_iff key other input).1 he
    rw [hw, he]
    exact (QueryCache.cacheQuery_self rawCache _ answer).trans
      (QueryCache.cacheQuery_self splitCache _ answer).symm
  · have hw : wire key other ≠ wire key input :=
      fun hwire => he ((canonicalize_eq_iff key other input).2 hwire)
    rw [QueryCache.cacheQuery_of_ne _ _ hw, QueryCache.cacheQuery_of_ne _ _ he]
    exact h other

private theorem run'_query {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (q : spec.Domain)
    (next : spec.Range q → OracleComp spec α) (state : σ) :
    (simulateQ impl ((liftM (OracleSpec.query q) :
      OracleComp spec (spec.Range q)) >>= next)).run' state =
    ((impl q).run state >>= fun step =>
      (simulateQ impl (next step.1)).run' step.2) := by
  simp [StateT.run'_eq, StateT.run_bind, map_bind]

/-- Equality of whole observable oracle computations, rather than equality
only of the output probabilities at one chosen event. -/
theorem simulation {α : Type} (key : BitVec 128) (program : OracleComp SplitWorld α)
    (rawCache : QueryCache HashSpec) (splitCache : Cache)
    (related : Related key rawCache splitCache) :
    (simulateQ (raw key) program).run' rawCache =
      (simulateQ (ordinary true key) program).run' splitCache := by
  induction program using OracleComp.inductionOn generalizing rawCache splitCache with
  | pure value => simp
  | query_bind q next ih =>
      rw [run'_query, run'_query]
      cases q with
      | inl coin =>
          change ((do let answer ← query (spec := unifSpec) coin
                      pure (answer, rawCache)) >>= fun step =>
            (simulateQ (raw key) (next step.1)).run' step.2) =
            ((do let answer ← query (spec := unifSpec) coin
                 pure (answer, splitCache)) >>= fun step =>
            (simulateQ (ordinary true key) (next step.1)).run' step.2)
          simp only [bind_assoc, pure_bind]
          exact bind_congr fun answer => ih answer _ _ related
      | inr input =>
          change ((HashSpec.randomOracle (wire key input)).run rawCache >>= fun step =>
            (simulateQ (raw key) (next step.1)).run' step.2) =
            ((SplitSpec.randomOracle (canonicalize key input)).run splitCache >>= fun step =>
            (simulateQ (ordinary true key) (next step.1)).run' step.2)
          rw [randomOracle.run_eq, randomOracle.run_eq, ← related input]
          cases hc : rawCache (wire key input) with
          | some answer =>
              simp only [pure_bind]
              exact ih answer _ _ related
          | none =>
              simp only [bind_assoc, pure_bind]
              apply bind_congr
              intro answer
              exact ih answer _ _ (related_update key _ _ related input answer)

theorem empty_cache_simulation {α : Type} (key : BitVec 128)
    (program : OracleComp SplitWorld α) :
    (simulateQ (raw key) program).run' ∅ =
      (simulateQ (ordinary true key) program).run' ∅ :=
  simulation key program ∅ ∅ (related_empty key)

end ShrincsGolfCandidate.ShrincsRandomizerRawBridge

#print axioms ShrincsGolfCandidate.ShrincsRandomizerRawBridge.related_update
#print axioms ShrincsGolfCandidate.ShrincsRandomizerRawBridge.simulation
#print axioms ShrincsGolfCandidate.ShrincsRandomizerRawBridge.empty_cache_simulation
