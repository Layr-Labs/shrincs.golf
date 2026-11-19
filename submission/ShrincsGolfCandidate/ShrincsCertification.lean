import ShrincsGolfCandidate.ShrincsMachine
import VCVio.EvalDist.Expectation

/-!
# Certificate bridges

The probability statements below follow from universal deterministic execution
facts. Their hypotheses are explicit: this file does not assert that the compiled
images refine the functional programs or satisfy universal resource bounds.
-/

namespace ShrincsGolfCandidate.ShrincsCertification

open ShrincsGolf OracleComp OracleComp.EvalDist

set_option backward.isDefEq.respectTransparency false

theorem randomOracle_property {α : Type} (program : OracleComp HashSpec α)
    (property : α → Prop) (h : ∀ hash, property (evalWithAnswerFn hash program)) :
    ∀ result ∈ support (withRandomOracle program), property result := by
  intro result hr
  rw [withRandomOracle, StateT.run'_eq, support_map] at hr
  obtain ⟨⟨value, cache⟩, hc, heq⟩ := hr
  dsimp at heq
  subst result
  obtain ⟨hash, _, hh⟩ :=
    (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support program ∅ value).mpr ⟨cache, hc⟩
  exact hh ▸ h hash

theorem randomOracle_probability_one (program : OracleComp HashSpec Bool)
    (h : ∀ hash, evalWithAnswerFn hash program = true) :
    Pr[= true | withRandomOracle program] = 1 := by
  have hp := (probEvent_eq_one_simulateQ_randomOracle_run_iff program ∅
    (fun result => result = true)).mpr (fun hash _ => h hash)
  simpa only [withRandomOracle, StateT.run'_eq, probOutput_map,
    probEvent_eq_eq_probOutput, Function.comp_def] using hp

/-- Both successful outputs and rejections must match, for every hash and input. -/
def OutputRefines : Prop :=
  ∀ hash program (input : Input ShrincsMachine.submission.sizes program),
    (evalWithAnswerFn hash (ShrincsMachine.submission.run program input)).output =
      evalWithAnswerFn hash (ShrincsContract.program ShrincsMachine.publicSeed program input)

theorem honest_success (refines : OutputRefines) (hash : Hash)
    (secret : SecretKey) (message : Message) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.honest secret message)).success = true := by
  have hk := (refines hash .keygen secret).trans
    (ShrincsContract.keygen_output hash ShrincsMachine.publicSeed secret)
  have hs := (refines hash .sign (secret, message)).trans
    (ShrincsContract.sign_output hash ShrincsMachine.publicSeed secret message)
  simp only [Submission.honest, evalWithAnswerFn_bind, hk, hs, evalWithAnswerFn_pure]
  change (evalWithAnswerFn hash (ShrincsMachine.submission.run .verify
    (message, _, _))).output.isSome = true
  rw [refines]
  change ((simulateQ hash (ShrincsContract.program ShrincsMachine.publicSeed .verify
    (message, _, _))).run).isSome = true
  rw [ShrincsContract.honest_correct]
  rfl

theorem all_messages_success (submission : Submission)
    (secret : SecretKey) (hash : Hash)
    (honest : ∀ message, (evalWithAnswerFn hash (submission.honest secret message)).success = true) :
    evalWithAnswerFn hash (submission.everyMessageSucceeds secret) = true := by
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn hash
        (forIn messages true fun message ok => do
          let result ← submission.honest secret message
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons message messages ih =>
        rw [List.forIn_cons]
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, honest, Bool.and_true]
        exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList

theorem completeness (refines : OutputRefines) : ShrincsMachine.submission.Completeness := by
  intro secret
  rw [randomOracle_probability_one _ (fun hash =>
    all_messages_success _ secret hash (honest_success refines hash secret))]
  exact tsub_le_self

/-- Resource refinement must cover arbitrary inputs and every deterministic hash. -/
def BlockBounds (submission : Submission) (limit : Program → Nat) : Prop :=
  ∀ hash program (input : Input submission.sizes program),
    (evalWithAnswerFn hash (submission.run program input)).compressions ≤ limit program

theorem honest_blocks (submission : Submission) (limit : Program → Nat)
    (bounds : BlockBounds submission limit) (hash : Hash)
    (secret : SecretKey) (message : Message) (program : Program) :
    (evalWithAnswerFn hash (submission.honest secret message)).compressions program ≤ limit program := by
  simp only [Submission.honest, evalWithAnswerFn_bind]
  split
  · simp only [evalWithAnswerFn_bind]
    split
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      cases program <;> simp only [Function.update_apply, reduceCtorEq, ↓reduceIte]
      · exact bounds hash .keygen secret
      · exact bounds hash .sign (secret, message)
      · exact bounds hash .verify _
    · simp only [evalWithAnswerFn_pure]
      cases program <;> simp only [Function.update_apply, reduceCtorEq, ↓reduceIte]
      · exact bounds hash .keygen secret
      · exact bounds hash .sign (secret, message)
      · exact Nat.zero_le _
  · simp only [evalWithAnswerFn_pure]
    cases program <;> simp only [Function.update_apply, reduceCtorEq, ↓reduceIte]
    · exact bounds hash .keygen secret
    · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem moment_of_bound (lambda budget count : Nat) (positive : 0 < budget)
    (bound : count ≤ budget) :
    (2 : ENNReal) ^ ((lambda : ℝ) * count / budget) ≤ (2 : ENNReal) ^ lambda := by
  rw [← ENNReal.rpow_natCast]
  apply ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < budget)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound) (Nat.cast_nonneg lambda)

theorem compression_budgets (submission : Submission) (limit : Program → Nat)
    (bounds : BlockBounds submission limit)
    (fits : ∀ program budget, program.budget = some budget → 0 < budget ∧ limit program ≤ budget) :
    submission.CompressionBudgets := by
  intro secret program budget hb
  rw [expectedValue_bind]
  apply expectedValue_le_of_le
  intro message
  apply expectedValue_le_of_support
  intro result hr
  have h := randomOracle_property (submission.honest secret message)
    (fun result => result.compressions program ≤ limit program)
    (fun hash => honest_blocks submission limit bounds hash secret message program) result hr
  exact moment_of_bound _ _ _ (fits program budget hb).1 (h.trans (fits program budget hb).2)

theorem candidate_budgets
    (bounds : BlockBounds ShrincsMachine.submission ShrincsContract.blockLimit) :
    ShrincsMachine.submission.CompressionBudgets := by
  apply compression_budgets _ _ bounds
  intro program budget hb
  cases program <;> simp only [Program.budget, Option.some.injEq, reduceCtorEq] at hb
  · subst budget; decide
  · subst budget; decide

/-- Assemble the certificate from output correctness, resource bounds, and security.
The numerical cycle ceiling here is the contract maximum, not a measured run. -/
theorem assemble (refines : OutputRefines)
    (blocks : BlockBounds ShrincsMachine.submission ShrincsContract.blockLimit)
    (cycles : ShrincsMachine.submission.VerificationCycles 11552000)
    (security : ShrincsMachine.submission.Security)
    (termination : ShrincsMachine.submission.Termination) :
    Certificate ShrincsMachine.submission 11552000 where
  admission := ShrincsMachine.admission
  completeness := completeness refines
  compressionBudgets := candidate_budgets blocks
  verificationCycles := cycles
  verificationCycleLimit := by decide
  security := security
  termination := termination

end ShrincsGolfCandidate.ShrincsCertification

#print axioms ShrincsGolfCandidate.ShrincsCertification.completeness
#print axioms ShrincsGolfCandidate.ShrincsCertification.candidate_budgets
#print axioms ShrincsGolfCandidate.ShrincsCertification.assemble
