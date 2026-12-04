/-
PLANNING SKELETON (ARCH stream). Never submitted. `sorry` is allowed in this directory only.

Everything together.

1. `certificate_of_streams`: the certificate from the eight second-level obligations, with NO `sorry`
   (its `#print axioms` line at the end must show `propext`, `Classical.choice`, `Quot.sound` only).
   This is the machine-checked decomposition.
2. One `sorry` per obligation still owed. INTEGRATION (l1/b-int, 2026-12-04): `spec_counts`,
   `correct_given_searches` (SPEC-B), `search_facts`, `tries_moment` (PROB, with SPEC-A's exact counts and
   SPEC-B's locality through `Skeleton/Integration`), `budget_numeric` (NUM) are proved theorems; left:
   `trace_facts` and `algorithm_bytes` (machine streams; the images of `Machine.lean` are still `opaque`),
   `blind_experiment` (security streams), and four statements of `Coverage` (see `big/OBLIGATIONS.md`).
3. The four exports in the shape of `submission/Solution.lean`.
-/
import ShrincsGolfCandidate.BigRung.Skeleton.Trace
import ShrincsGolfCandidate.BigRung.Skeleton.Moment
import ShrincsGolfCandidate.BigRung.Skeleton.Coverage
import ShrincsGolfCandidate.BigRung.Skeleton.RvCurrent
import ShrincsGolfCandidate.BigRung.Skeleton.FramingChecks
import ShrincsGolfCandidate.BigRung.Skeleton.Integration
import ShrincsGolfCandidate.BigRung.M.Main.TraceFactsTrees
import ShrincsGolfCandidate.BigRung.Sec.BlindExperimentClosed

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf

/-! ### The machine-checked decomposition -/

/-- **The certificate from what the streams owe.**

| hypothesis | stream | content |
|---|---|---|
| `TraceFacts` | KEYGEN-M, SIGN-M, VERIFY-M | admission; same output and same oracle inputs as the functional programs, per hash; verify cycles; termination |
| `SpecCounts` | SPEC | compressions of the functional programs: 385,023; 3,423,740 + tries; at most 2,185 |
| `CorrectGivenSearches` | SPEC | functional correctness when every search succeeds |
| `SearchFacts` | SPEC, NUM | counter injective; signed values ignore layer-digest answers; acceptance rates; the union bound |
| `TriesMoment` | PROB | `E[z^tries] ≤` product of the five loop factors, uniform table |
| `BudgetNumeric` | NUM | `z^c0` times the five factors `≤ 2^16` |
| `BlindFacts E` | SEC-GAME, SEC-RATES, SEC-EXTRACT, SEC-COVER | game hops and classification; rate table; mean price |
-/
theorem certificate_of_streams (t : TraceFacts) (c : SpecCounts) (hc : CorrectGivenSearches)
    (s : SearchFacts) (m : TriesMoment) (n : BudgetNumeric) (E : BlindExperiment) (F : BlindFacts E) :
    Certificate submission CYCLE_CLAIM :=
  certificate_of (machineFacts_of t c) hc (searchFailureBound_of s) (signMomentBound_of m n)
    (functionalSecurity_of E F)

/-! ### What each stream owes (one `sorry` each) -/

/-- KEYGEN-M, SIGN-M, VERIFY-M: refinement of the three hand-written images. -/
theorem trace_facts : TraceFacts := M.Main.traceFacts

/-- SPEC: compression counts of the functional programs. -/
theorem spec_counts : SpecCounts := Spec.spec_counts

/-- SPEC: functional correctness, conditioned on the searches. -/
theorem correct_given_searches : CorrectGivenSearches := Spec.correct_given_searches

/-- SPEC (framing, codecs, honest structure) and NUM (the union bound). -/
theorem search_facts : SearchFacts := Prob.searchFacts_of layerMessageLocal rateFacts

/-- PROB: moment of the search tries of one signing run (gap (ii)). -/
theorem tries_moment : TriesMoment := Prob.triesMoment_of layerMessageLocal rateFacts

/-- NUM: the budget inequality. -/
theorem budget_numeric : BudgetNumeric := Num.budget_numeric

/-- SEC-*: the blind experiment and its facts (gap (iii) is inside `BlindFacts.winning`). -/
theorem blind_experiment : ∃ E : BlindExperiment, BlindFacts E :=
  ShrincsGolfCandidate.BigRung.Sec.BlindExperimentClosed.blind_experiment

/-- **M2 in the integrated tree**: completeness and compression budgets of the submission from the machine
facts ALONE (every other hypothesis is now a proved theorem). -/
theorem completeness_and_budgets_of_trace (t : TraceFacts) :
    submission.Completeness ∧ submission.CompressionBudgets :=
  Prob.completeness_and_budgets t spec_counts correct_given_searches layerMessageLocal rateFacts

/-! ### The certificate and the exports -/

/-- The security of the functional scheme. -/
theorem functional_security : FunctionalSecurity := by
  obtain ⟨E, F⟩ := blind_experiment
  exact functionalSecurity_of E F

/-- The certificate. -/
theorem certificate : Certificate submission CYCLE_CLAIM := by
  obtain ⟨E, F⟩ := blind_experiment
  exact certificate_of_streams trace_facts spec_counts correct_given_searches search_facts
    tries_moment budget_numeric E F

/-- `A` of the draft images of `big/rv/build/manifest.json` (2026-12-04): 788 + 2,416 + 1,872 code bytes
plus the packed 625-byte table in sign and verify and its 18-byte entry-3 prefix in keygen. A placeholder: it changes with every edit of the images. -/
def ALGORITHM_BYTES_DRAFT : ℕ := 6344

namespace Challenge

/-- `ShrincsGolf.Challenge.submission`. -/
noncomputable def submission : ShrincsGolf.Submission := Skeleton.submission

theorem signature_bytes : submission.sizes.signature = 3312 := rfl

theorem layout_offsets : submission.layout =
    { message := 0, secretKey := 32, publicKey := 64, signature := 2048 } := rfl

/-- MLIB's `Image.algorithm_bytes` (the skeleton's submission is MLIB's, `submission_eq_image`). -/
theorem algorithm_bytes :
    (submission.image .keygen).byteSize + (submission.image .sign).byteSize +
      (submission.image .verify).byteSize = ALGORITHM_BYTES_DRAFT := by
  obtain ⟨h1, h2, h3⟩ := ShrincsGolfCandidate.BigRung.Image.image_bytes
  simp only [submission, Skeleton.submission, Skeleton.image, Skeleton.keygenImage, Skeleton.signImage,
    Skeleton.verifyImage, h1, h2, h3, ALGORITHM_BYTES_DRAFT]

theorem certificate : ShrincsGolf.Certificate submission 662400 := by
  have h := Skeleton.certificate
  rw [show CYCLE_CLAIM = 662400 from rfl] at h
  exact h

end Challenge

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.certificate_of_streams
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.Challenge.signature_bytes
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.Challenge.layout_offsets
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.Challenge.certificate
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.spec_counts
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.correct_given_searches
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.search_facts
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.tries_moment
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.budget_numeric
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.mixture_le
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.completeness_and_budgets_of_trace
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.functional_security
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.Challenge.algorithm_bytes
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.meanPrice_le
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.price_mono
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.ChildClosure.closure_eq_derivable
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.ChildClosure.not_derivable_gives_step
