/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

The top-level decomposition of the certificate. `certificate_of` derives
`ShrincsGolf.Certificate submission 662400` from five named obligations and one bridge lemma:

| obligation | what it is | owner |
|---|---|---|
| `MachineFacts` | per-run, per-hash facts about the three images | KEYGEN-M, SIGN-M, VERIFY-M |
| `CorrectGivenSearches` | functional correctness when every search succeeds | SPEC |
| `SearchFailureBound` | some search fails, for a uniform finite table | PROB (retry loops) |
| `SignMomentBound` | exponential moment of the search tries, for a uniform finite table | PROB (retry loops) |
| `FunctionalSecurity` | the contract's game on the functional programs | SEC-* |
| `table_model` (bridge) | lazy oracle = uniform table on a finite superset of the footprint | PROB |

The derivation is machine-checked: `#print axioms certificate_of` at the end of this file lists
`propext`, `Classical.choice`, `Quot.sound` and nothing else (`table_model` is proved in `LazyEager`).
`certificate_of'` is the same statement with the bridge as a hypothesis.

Second level (other files of this directory): `MachineFacts` from `TraceFacts` + `SpecCounts` (`Trace`),
`SearchFailureBound` from `SearchFacts` + KT-1 (`Searches`), `SignMomentBound` from `TriesMoment` +
`BudgetNumeric` (`Moment`), `FunctionalSecurity` from `BlindFacts` (`SecurityPlan`). `Streams` puts the
levels together and lists what each stream owes.
-/
import ShrincsGolfCandidate.BigRung.Skeleton.Honest
import ShrincsGolfCandidate.BigRung.Skeleton.LazyEager
import ShrincsGolfCandidate.BigRung.Skeleton.SecurityTransfer

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

/-! ### The obligations -/

/-- **Functional correctness, conditioned.** For every hash function and secret key: if every search
(the digest search of every message, the layer search of every one-time key) accepts within its cutoff,
then for every message keygen, sign and verify of the functional scheme succeed and verify accepts.
The reference's `honest_correct`, conditioned on the searches. -/
def CorrectGivenSearches : Prop :=
  ∀ (hash : Hash) (sk : SecretKey),
    (∀ s, SearchSucceeds hash sk s) → ∀ msg, FunctionalSuccess hash sk msg

/-- **Completeness, table form.** Against a uniform table on any finite set of inputs that contains the
one-block inputs, some search of the key fails with probability at most `2^-128`
(the frozen cutoffs give `2^-190.6`). -/
def SearchFailureBound : Prop :=
  ∀ (sk : SecretKey) (D : Finset Query), oneBlockQueries ⊆ D →
    Pr[fun g => ∃ s, ¬ SearchSucceeds (tableHash D g) sk s | sampleTable D] ≤ FAILURE

/-- **Signing budget, table form.** Against a uniform table, for every key and every message,
`E[2^(16 (c0 + T) / B)] ≤ 2^16` with `c0 = 3,423,740` and `T` the search tries of the signing run. -/
def SignMomentBound : Prop :=
  ∀ (sk : SecretKey) (msg : Message) (D : Finset Query), oneBlockQueries ⊆ D →
    expectedValue (sampleTable D) (fun g => (2 : ENNReal) ^
      ((COMPRESSION_TAIL_PARAMETER : ℝ) *
        ((SIGN_FIXED_BLOCKS + signTries (tableHash D g) sk msg : ℕ) : ℝ) / (BUDGET_SIGN : ℝ)))
      ≤ (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER

/-- **Security of the functional scheme** in the contract's game: `Pr[win and calls ≤ Q] ≤ Q / 2^127`
with the functional programs in place of the images. -/
def FunctionalSecurity : Prop := ShrincsSecurityGame.Secure Spec.program

/-- The bridge of gap (i), as a hypothesis (`table_model` discharges it). -/
def TableModels : Prop :=
  ∀ {α : Type} (prog : OracleComp HashSpec α) (E : Finset Query),
    ∃ D : Finset Query, E ⊆ D ∧ TableModel prog D

/-! ### Field by field -/

/-- Completeness from: output refinement, conditioned correctness, the table failure bound. -/
theorem completeness_of (bridge : TableModels) (m : MachineFacts) (hc : CorrectGivenSearches)
    (hf : SearchFailureBound) : submission.Completeness := by
  intro sk
  obtain ⟨D, hE, hD⟩ := bridge (submission.everyMessageSucceeds sk) oneBlockQueries
  rw [hD.probOutput_eq]
  refine le_trans (one_sub_le_probEvent_sampleTable
    (p := fun g => ∀ s, SearchSucceeds (tableHash D g) sk s) ?_) (probEvent_mono ?_)
  · refine le_trans (probEvent_mono ?_) (hf sk D hE)
    intro g _ hg
    exact not_forall.mp hg
  · intro g _ hg
    apply everyMessageSucceeds_eq_true
    intro msg
    obtain ⟨pk, sig, hk, hs, hv⟩ := hc (tableHash D g) sk hg msg
    exact honest_success submission _ sk msg pk sig
      ((m.output _ .keygen sk).trans hk) ((m.output _ .sign (sk, msg)).trans hs)
      ((m.output _ .verify (msg, pk, sig)).trans hv)

/-- Compression budgets from: the two machine counts and the table moment bound. Key generation is
deterministic, so its moment bound is pointwise. The bound holds for every message, not only on
average over the message. -/
theorem compressionBudgets_of (bridge : TableModels) (m : MachineFacts) (hm : SignMomentBound) :
    submission.CompressionBudgets := by
  intro sk program budget hb
  rw [expectedValue_bind]
  apply expectedValue_le_of_le
  intro msg
  obtain ⟨D, hE, hD⟩ := bridge (submission.honest sk msg) oneBlockQueries
  rw [hD.expectedValue_eq]
  cases program with
  | keygen =>
      simp only [Program.budget, Option.some.injEq] at hb
      subst hb
      apply expectedValue_le_of_le
      intro g
      rw [honest_keygen_compressions]
      exact moment_of_bound _ _ _ (by decide) ((m.keygenBlocks _ sk).trans (by decide))
  | sign =>
      simp only [Program.budget, Option.some.injEq] at hb
      subst hb
      refine le_trans (expectedValue_mono _ fun g => ?_) (hm sk msg D hE)
      exact moment_mono _ _ ((honest_sign_compressions_le submission _ sk msg).trans (m.signBlocks _ sk msg))
  | verify => simp [Program.budget] at hb

/-- The universal compression ceiling from the machine bound: `5024 × 2185 ≤ 4121 × 3312`. -/
theorem verificationCompressionLimit_of (m : MachineFacts) :
    submission.VerificationCompressionLimit := by
  intro hash input
  calc VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR *
        (evalWithAnswerFn hash (submission.run .verify input)).compressions
      ≤ VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_BLOCKS :=
        Nat.mul_le_mul_left _ (m.verifyBlocks hash input)
    _ ≤ VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * submission.sizes.signature := by decide

/-- Security from: functional security, output refinement, call transfer. -/
theorem security_of (m : MachineFacts) (hs : FunctionalSecurity) : submission.Security :=
  security_transfer submission Spec.program hs m.output m.calls

/-! ### The certificate -/

/-- **The decomposition, with the bridge as a hypothesis: no `sorry` anywhere below it.** -/
theorem certificate_of' (bridge : TableModels) (m : MachineFacts) (hc : CorrectGivenSearches)
    (hf : SearchFailureBound) (hm : SignMomentBound) (hs : FunctionalSecurity) :
    Certificate submission CYCLE_CLAIM where
  admission := m.admission
  completeness := completeness_of bridge m hc hf
  compressionBudgets := compressionBudgets_of bridge m hm
  verificationCycles := m.verifyCycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := verificationCompressionLimit_of m
  security := security_of m hs
  termination := m.termination

/-- The decomposition with `table_model` plugged in. -/
theorem certificate_of (m : MachineFacts) (hc : CorrectGivenSearches) (hf : SearchFailureBound)
    (hm : SignMomentBound) (hs : FunctionalSecurity) : Certificate submission CYCLE_CLAIM :=
  certificate_of' (fun prog E => table_model prog E) m hc hf hm hs

end ShrincsGolfCandidate.BigRung.Skeleton

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.certificate_of'
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.certificate_of
