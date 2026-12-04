/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

The contract's honest experiment under ONE fixed hash function, for any submission: what
`Submission.honest` and `Submission.everyMessageSucceeds` return and charge, in terms of the three runs.
Ported from the reference's `ShrincsCertification` (`honest_success`, `all_messages_success`,
`honest_blocks`), restated against the current contract instead of `LegacyGolf`.
-/
import ShrincsGolf
import VCVio.EvalDist.Expectation

namespace ShrincsGolfCandidate.BigRung.Skeleton

open ShrincsGolf OracleComp OracleSpec

set_option backward.isDefEq.respectTransparency false

/-- If, under `hash`, keygen returns `pk`, signing returns `sig` and verification of that pair accepts,
the honest experiment succeeds. -/
theorem honest_success (submission : Submission) (hash : Hash) (sk : SecretKey) (msg : Message)
    (pk : PublicKey) (sig : Bytes submission.sizes.signature)
    (hk : (evalWithAnswerFn hash (submission.run .keygen sk)).output = some pk)
    (hs : (evalWithAnswerFn hash (submission.run .sign (sk, msg))).output = some sig)
    (hv : (evalWithAnswerFn hash (submission.run .verify (msg, pk, sig))).output = some ()) :
    (evalWithAnswerFn hash (submission.honest sk msg)).success = true := by
  simp only [Submission.honest, evalWithAnswerFn_bind, hk, hs, evalWithAnswerFn_pure]
  rw [hv]
  rfl

/-- If the honest experiment succeeds for every message under `hash`, the all-messages experiment
returns `true` under `hash`. -/
theorem everyMessageSucceeds_eq_true (submission : Submission) (sk : SecretKey) (hash : Hash)
    (honest : ∀ msg, (evalWithAnswerFn hash (submission.honest sk msg)).success = true) :
    evalWithAnswerFn hash (submission.everyMessageSucceeds sk) = true := by
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn hash
        (forIn messages true fun message ok => do
          let result ← submission.honest sk message
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons message messages ih =>
        rw [List.forIn_cons]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, honest, Bool.and_true]
        exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

/-- Key generation is always reached: the honest experiment charges it its own compressions. -/
theorem honest_keygen_compressions (submission : Submission) (hash : Hash) (sk : SecretKey)
    (msg : Message) :
    (evalWithAnswerFn hash (submission.honest sk msg)).compressions .keygen =
      (evalWithAnswerFn hash (submission.run .keygen sk)).compressions := by
  simp only [Submission.honest, evalWithAnswerFn_bind]
  split
  · simp only [evalWithAnswerFn_bind]
    split
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      simp only [Function.update_apply, reduceCtorEq, ↓reduceIte]
    · simp only [evalWithAnswerFn_pure]
      simp only [Function.update_apply, reduceCtorEq, ↓reduceIte]
  · simp only [evalWithAnswerFn_pure]
    simp only [Function.update_apply, ↓reduceIte]

/-- Signing is charged its own compressions when it is reached and zero otherwise. -/
theorem honest_sign_compressions_le (submission : Submission) (hash : Hash) (sk : SecretKey)
    (msg : Message) :
    (evalWithAnswerFn hash (submission.honest sk msg)).compressions .sign ≤
      (evalWithAnswerFn hash (submission.run .sign (sk, msg))).compressions := by
  simp only [Submission.honest, evalWithAnswerFn_bind]
  split
  · simp only [evalWithAnswerFn_bind]
    split
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      simp only [Function.update_apply, reduceCtorEq, ↓reduceIte]
      exact le_rfl
    · simp only [evalWithAnswerFn_pure]
      simp only [Function.update_apply, ↓reduceIte]
      exact le_rfl
  · simp only [evalWithAnswerFn_pure]
    simp only [Function.update_apply, reduceCtorEq, ↓reduceIte]
    exact Nat.zero_le _

/-- A pointwise bound on a count gives the moment bound (the reference's `moment_of_bound`). -/
theorem moment_of_bound (lambda budget count : ℕ) (positive : 0 < budget) (bound : count ≤ budget) :
    (2 : ENNReal) ^ ((lambda : ℝ) * count / budget) ≤ (2 : ENNReal) ^ lambda := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (Nat.cast_nonneg lambda)

/-- The moment functional is monotone in the count. -/
theorem moment_mono (lambda budget : ℕ) {a b : ℕ} (h : a ≤ b) :
    (2 : ENNReal) ^ ((lambda : ℝ) * (a : ℝ) / (budget : ℝ)) ≤
      (2 : ENNReal) ^ ((lambda : ℝ) * (b : ℝ) / (budget : ℝ)) := by
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg budget)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg lambda)

end ShrincsGolfCandidate.BigRung.Skeleton
