/-
Stream PROB, milestone M2 (retry loops closed): completeness and the compression budgets of the contract
from the machine and functional facts other streams owe, with gaps (i) (lazy oracle vs finite table) and
(ii) (independence of the sequential searches) closed and every numeral checked by the kernel.

Hypotheses left, with owners:
* `TraceFacts` (KEYGEN-M, SIGN-M, VERIFY-M), `SpecCounts`, `CorrectGivenSearches` (SPEC-B): as in the
  skeleton;
* `LayerMessageLocal` (SPEC-B): the field `SearchFacts.layerMessage_local`; `layerMessage` is `opaque` in
  the skeleton, so nobody can prove it before SPEC-B defines it;
* `RateFacts` (SPEC-A): the two codec counts (`AdmissibleCount`, `LayerAcceptCount`).
-/
import ShrincsGolfCandidate.BigRung.Prob.Completeness
import ShrincsGolfCandidate.BigRung.Num.BudgetNumeric
import ShrincsGolfCandidate.BigRung.Skeleton.Trace

namespace ShrincsGolfCandidate.BigRung.Prob

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist ShrincsGolfCandidate.BigRung.Skeleton

/-- **Moment of the search tries** (`Skeleton.TriesMoment`, gap (ii)): for every key, message and finite
table domain `D ⊇` one-block inputs, `E[z^signTries] ≤ G_D · G_0 · G_1 · G_2 · G_3`. -/
theorem triesMoment_of (loc : LayerMessageLocal) (rates : RateFacts) : TriesMoment := by
  intro sk msg D hD
  have h := expectedValue_signTries_le sk msg hD loc budgetBase Num.one_le_budgetBase
    (by rw [rate_digest rates.digest]; exact Num.digestRejectBound_mul_lt)
    (fun i => by rw [rate_layer rates i]; exact Num.layerRejectBound_mul_lt i)
  rw [rate_digest rates.digest] at h
  simp only [rate_layer rates] at h
  exact h

/-- **M2.** The contract's completeness and compression-budget fields for the submission, from the trace
facts of the images, the functional counts and correctness, the locality of the signed values and the two
codec counts. -/
theorem completeness_and_budgets (t : TraceFacts) (c : SpecCounts) (hc : CorrectGivenSearches)
    (loc : LayerMessageLocal) (rates : RateFacts) :
    submission.Completeness ∧ submission.CompressionBudgets :=
  ⟨completeness_of (fun prog E => table_model prog E) (machineFacts_of t c) hc
      (searchFailureBound_of' loc rates),
    compressionBudgets_of (fun prog E => table_model prog E) (machineFacts_of t c)
      (signMomentBound_of (triesMoment_of loc rates) Num.budget_numeric)⟩

end ShrincsGolfCandidate.BigRung.Prob

#print axioms ShrincsGolfCandidate.BigRung.Prob.triesMoment_of
#print axioms ShrincsGolfCandidate.BigRung.Prob.completeness_and_budgets
