import ShrincsGolfCandidate.ShrincsCertification
import ShrincsGolfCandidate.ShrincsTranscript

/-!
# Functional security game and exact machine-game boundary

This module defines Candidate 1's functional game using the contract's shared
oracle, signing log, freshness rule, lifetime and actual-run counter. It does
not assert that the game is secure. The machine transfer theorem requires
oracle-computation equality, which is stronger than deterministic output
refinement and has not yet been proved for the compiled images.
-/

namespace ShrincsGolfCandidate.ShrincsSecurityGame

open ShrincsGolf OracleComp OracleSpec
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

abbrev Programs (sizes : Sizes) :=
  (program : Program) → Input sizes program → OracleComp HashSpec (Option (Output sizes program))

def machinePrograms (submission : Submission) : Programs submission.sizes :=
  fun program input => RunResult.output <$> submission.run program input

def signingOracle {sizes : Sizes} (programs : Programs sizes) (secret : SecretKey) :
    QueryImpl (SigningSpec sizes) (WriterT (SigningLog sizes) (OracleComp World)) :=
  QueryImpl.withLogging fun message =>
    liftM (programs .sign (secret, message))

def interact {sizes : Sizes} (programs : Programs sizes) (secret : SecretKey)
    (adversary : Adversary sizes) (pk : PublicKey) :
    OracleComp World (Option (Forgery sizes) × SigningLog sizes) :=
  (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
    signingOracle programs secret) (adversary pk)).run

def checkForgery {sizes : Sizes} (programs : Programs sizes) (pk : PublicKey)
    (log : SigningLog sizes) : Forgery sizes → OracleComp HashSpec Bool
  | .signature message signature => do
      let accepted ← programs .verify (message, pk, signature)
      return accepted.isSome && decide (¬ log.Contains message signature)

def game {sizes : Sizes} (programs : Programs sizes) (adversary : Adversary sizes) :
    OracleComp World Bool := do
  let secret ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
  let some pk ← liftM (programs .keygen secret) | return false
  let (final, log) ← interact programs secret adversary pk
  let some forgery := final | return false
  let forged ← liftM (checkForgery programs pk log forgery)
  return decide log.WithinLifetime && forged

def experiment {sizes : Sizes} (programs : Programs sizes) (adversary : Adversary sizes) :
    ProbComp (Bool × Nat) :=
  (simulateQ countedOracle (game programs adversary)).run.run' ∅

def tracedExperiment {sizes : Sizes} (programs : Programs sizes) (adversary : Adversary sizes) :
    ProbComp (Bool × ShrincsTranscript.Transcript) :=
  ShrincsTranscript.run (game programs adversary)

theorem transcript_experiment {sizes : Sizes} (programs : Programs sizes)
    (adversary : Adversary sizes) :
    (fun result => (result.1, ShrincsTranscript.tally result.2)) <$>
      tracedExperiment programs adversary = experiment programs adversary :=
  ShrincsTranscript.run_counted (game programs adversary)

/-- The actual-run budget event is preserved, including executions whose
number of queries depends on earlier answers. -/
theorem transcript_budget_probability {sizes : Sizes} (programs : Programs sizes)
    (adversary : Adversary sizes) (Q : Nat) :
    Pr[fun result => result.1 = true ∧ ShrincsTranscript.tally result.2 ≤ Q |
      tracedExperiment programs adversary] =
    Pr[fun result => result.1 = true ∧ result.2 ≤ Q | experiment programs adversary] := by
  rw [← transcript_experiment, probEvent_map]
  rfl

def Secure {sizes : Sizes} (programs : Programs sizes) : Prop :=
  ∀ (adversary : Adversary sizes) (Q : Nat), 1 ≤ Q →
    Pr[fun result => result.1 = true ∧ result.2 ≤ Q | experiment programs adversary] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS

abbrev candidate : Programs ShrincsMachine.submission.sizes :=
  ShrincsContract.program ShrincsMachine.publicSeed

/-- A failed signing response (`none`) is still one recorded request. -/
theorem signingOracle_run {sizes : Sizes} (programs : Programs sizes)
    (secret : SecretKey) (message : Message) :
    (signingOracle programs secret message).run =
      (do let answer ← liftM (programs .sign (secret, message))
          pure (answer, [⟨message, answer⟩])) :=
  QueryImpl.run_withLogging_apply _ _

/-- Strong freshness rejects an already returned message/signature pair.
The verification computation is retained, so its hash queries still count. -/
theorem replay_fails {sizes : Sizes} (programs : Programs sizes) (pk : PublicKey)
    (log : SigningLog sizes) (message : Message) (signature : Bytes sizes.signature)
    (replayed : log.Contains message signature) :
    checkForgery programs pk log (.signature message signature) =
      (fun _ => false) <$> programs .verify (message, pk, signature) := by
  simp only [checkForgery, replayed, not_true_eq_false, decide_false, Bool.and_false,
    map_eq_pure_bind]

theorem machine_signingOracle (submission : Submission) (secret : SecretKey) :
    signingOracle (machinePrograms submission) secret = submission.signingOracle secret := by
  unfold signingOracle Submission.signingOracle
  congr 1
  funext message
  simp only [machinePrograms, map_eq_pure_bind, liftM_bind, liftM_pure]

theorem machine_interact (submission : Submission) (secret : SecretKey)
    (adversary : Adversary submission.sizes) (pk : PublicKey) :
    interact (machinePrograms submission) secret adversary pk =
      submission.interact secret adversary pk := by
  simp only [interact, Submission.interact, machine_signingOracle]

theorem machine_checkForgery (submission : Submission) (pk : PublicKey)
    (log : SigningLog submission.sizes) (forgery : Forgery submission.sizes) :
    checkForgery (machinePrograms submission) pk log forgery =
      submission.checkForgery pk log forgery := by
  cases forgery
  simp only [checkForgery, Submission.checkForgery, machinePrograms, bind_map_left]

/-- Exact equality before random-oracle interpretation preserves adaptive
observations, including all hash calls made by the honest programs. -/
theorem machine_game (submission : Submission) (adversary : Adversary submission.sizes) :
    game (machinePrograms submission) adversary = submission.game adversary := by
  simp only [game, Submission.game, machine_interact, machine_checkForgery,
    machinePrograms, liftM_map, bind_map_left]
  congr 1
  funext secret
  congr 1
  funext run
  cases run.output with
  | none => rfl
  | some pk =>
      dsimp only
      congr 1
      funext result
      rcases result with ⟨final, log⟩
      cases final <;> rfl

theorem machine_experiment (submission : Submission) (adversary : Adversary submission.sizes) :
    experiment (machinePrograms submission) adversary =
      submission.securityExperiment adversary := by
  simp only [experiment, Submission.securityExperiment, machine_game]

theorem machine_transcript (submission : Submission) (adversary : Adversary submission.sizes) :
    (fun result => (result.1, ShrincsTranscript.tally result.2)) <$>
      tracedExperiment (machinePrograms submission) adversary =
      submission.securityExperiment adversary := by
  rw [transcript_experiment, machine_experiment]

/-- This relation preserves the full oracle computation, not only its result
under a fixed deterministic hash. No compiled-image proof is assumed here. -/
def OracleRefines : Prop :=
  ∀ program input, machinePrograms ShrincsMachine.submission program input =
    candidate program input

theorem programs_eq (refines : OracleRefines) :
    machinePrograms ShrincsMachine.submission = candidate := by
  funext program input
  exact refines program input

theorem experiment_eq (refines : OracleRefines)
    (adversary : Adversary ShrincsMachine.submission.sizes) :
    ShrincsMachine.submission.securityExperiment adversary = experiment candidate adversary := by
  rw [← machine_experiment, programs_eq refines]

theorem security_transfer (refines : OracleRefines) (secure : Secure candidate) :
    ShrincsMachine.submission.Security := by
  intro adversary Q hQ
  rw [experiment_eq refines]
  exact secure adversary Q hQ

theorem output_refines (refines : OracleRefines) : ShrincsCertification.OutputRefines := by
  intro hash program input
  have h := congrArg (evalWithAnswerFn hash) (refines program input)
  simpa only [machinePrograms, evalWithAnswerFn_map] using h

end ShrincsGolfCandidate.ShrincsSecurityGame

#print axioms ShrincsGolfCandidate.ShrincsSecurityGame.machine_game
#print axioms ShrincsGolfCandidate.ShrincsSecurityGame.machine_experiment
#print axioms ShrincsGolfCandidate.ShrincsSecurityGame.machine_transcript
#print axioms ShrincsGolfCandidate.ShrincsSecurityGame.transcript_budget_probability
#print axioms ShrincsGolfCandidate.ShrincsSecurityGame.replay_fails
#print axioms ShrincsGolfCandidate.ShrincsSecurityGame.security_transfer
#print axioms ShrincsGolfCandidate.ShrincsSecurityGame.output_refines
