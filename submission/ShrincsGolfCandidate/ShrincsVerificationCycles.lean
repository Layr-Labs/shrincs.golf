import ShrincsGolfCandidate.ShrincsVerifyTerminal
import ShrincsGolfCandidate.ShrincsSignPairHelper

/-! Universal resource bounds for the submitted verifier image. -/
namespace ShrincsGolfCandidate.ShrincsVerificationCycles
open LegacyGolf LegacyGolf.Riscv ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

theorem execution (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage CYCLE_LIMIT
      (initialState ShrincsMachine.submission .verify (message, pk, sig))) =
      ShrincsVerifyTerminal.result hash message pk sig := by
  have h := ShrincsVerifyTerminal.execute_loaded hash message pk sig (CYCLE_LIMIT-2359166)
  rw [Nat.sub_add_cancel (by decide : 2359166 ≤ CYCLE_LIMIT)] at h
  exact h

theorem run_bounds (hash : Hash) (input : Input ShrincsMachine.submission.sizes .verify) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .verify input)).cycles ≤ 3229768 ∧
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .verify input)).compressions ≤ 2865 := by
  rcases input with ⟨message, pk, sig⟩
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage CYCLE_LIMIT
    (initialState ShrincsMachine.submission .verify (message, pk, sig)))).cycles ≤ 3229768 ∧
    (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage CYCLE_LIMIT
    (initialState ShrincsMachine.submission .verify (message, pk, sig)))).compressions ≤ 2865
  rw [execution]
  exact ShrincsVerifyTerminal.bounds hash message pk sig

theorem verification_cycles : ShrincsMachine.submission.VerificationCycles 11552000 := by
  intro hash input
  exact Nat.le_trans (run_bounds hash input).1 (by decide)

theorem verification_termination (hash : Hash) (input : Input ShrincsMachine.submission.sizes .verify) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .verify input)).cycles < CYCLE_LIMIT :=
  Nat.lt_of_le_of_lt (run_bounds hash input).1 (by decide)

end ShrincsGolfCandidate.ShrincsVerificationCycles
#print axioms ShrincsGolfCandidate.ShrincsVerificationCycles.verification_cycles
#print axioms ShrincsGolfCandidate.ShrincsVerificationCycles.verification_termination
