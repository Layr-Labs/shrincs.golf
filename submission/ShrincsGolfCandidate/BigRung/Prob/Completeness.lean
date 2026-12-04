/-
Stream PROB. Completeness of the retry loops (gap (i) chain made real).

* `searchFacts_of`: the skeleton's `SearchFacts` from `LayerMessageLocal` (SPEC-B) and `RateFacts`
  (SPEC-A); the other two fields are proved here (`Framing.counter_injective`,
  `Num.completeness_numeric`).
* `searchFailureBound_of'`: `Skeleton.SearchFailureBound` (uniform table on any finite `D ⊇` one-block
  inputs), by the skeleton's `searchFailureBound_of` (KT-1 on the table, proved there without `sorry`).
* `lazy_completeness`: the same bound for the contract's LAZILY sampled oracle, for ANY program and any
  property of its output that holds whenever every search of the key succeeds: through `table_model`
  (`Skeleton.LazyEager`), with the program's own finite footprint joined to the one-block inputs.
-/
import ShrincsGolfCandidate.BigRung.Prob.Rates
import ShrincsGolfCandidate.BigRung.Prob.Sequential

namespace ShrincsGolfCandidate.BigRung.Prob

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist ShrincsGolfCandidate.BigRung.Skeleton

/-- The scheme facts behind the failure bound, from the two facts other streams owe. -/
theorem searchFacts_of (loc : LayerMessageLocal) (rates : RateFacts) : SearchFacts where
  counter_injective := counter_injective
  layerMessage_local := loc
  rate := rate_le rates
  numeric := Num.completeness_numeric

/-- **Completeness, table form.** -/
theorem searchFailureBound_of' (loc : LayerMessageLocal) (rates : RateFacts) : SearchFailureBound :=
  searchFailureBound_of (searchFacts_of loc rates)

/-- **Completeness under the contract's lazy random oracle.** For every program and every property of its
output that holds under every hash function for which all searches of `sk` succeed, the property holds with
probability at least `1 - 2^-128` when the program runs against the lazily sampled oracle on the infinite
input domain. -/
theorem lazy_completeness (loc : LayerMessageLocal) (rates : RateFacts) (sk : SecretKey) {α : Type}
    (prog : OracleComp HashSpec α) (P : α → Prop)
    (hP : ∀ hash, (∀ s, SearchSucceeds hash sk s) → P (evalWithAnswerFn hash prog)) :
    1 - FAILURE ≤ Pr[P | withRandomOracle prog] := by
  obtain ⟨D, hE, hD⟩ := table_model prog oneBlockQueries
  rw [hD.probEvent_eq]
  refine le_trans (one_sub_le_probEvent_sampleTable
    (p := fun g => ∀ s, SearchSucceeds (tableHash D g) sk s) ?_) (probEvent_mono ?_)
  · refine le_trans (probEvent_mono ?_) (searchFailureBound_of' loc rates sk D hE)
    intro g _ hg
    exact not_forall.mp hg
  · intro g _ hg
    exact hP _ hg

end ShrincsGolfCandidate.BigRung.Prob

#print axioms ShrincsGolfCandidate.BigRung.Prob.searchFailureBound_of'
#print axioms ShrincsGolfCandidate.BigRung.Prob.lazy_completeness
