import ShrincsGolfCandidate.ShrincsKeygenBounds
import ShrincsGolfCandidate.ShrincsVerificationCycles
import ShrincsGolfCandidate.ShrincsCertification

/-! The remaining resource obligations concern only the signing image. -/
namespace ShrincsGolfCandidate.ShrincsMachineResources
open ShrincsGolf

theorem block_bounds
    (sign : ∀ hash (input : Input ShrincsMachine.submission.sizes .sign),
      (evalWithAnswerFn hash (ShrincsMachine.submission.run .sign input)).compressions ≤
        ShrincsContract.blockLimit .sign) :
    ShrincsCertification.BlockBounds ShrincsMachine.submission ShrincsContract.blockLimit := by
  intro hash program input
  cases program with
  | keygen => exact ShrincsKeygenBounds.compression_bound hash input
  | sign => exact sign hash input
  | verify => exact Nat.le_trans (ShrincsVerificationCycles.run_bounds hash input).2 (by decide)

theorem termination
    (sign : ∀ hash (input : Input ShrincsMachine.submission.sizes .sign),
      (evalWithAnswerFn hash (ShrincsMachine.submission.run .sign input)).cycles < CYCLE_LIMIT) :
    ShrincsMachine.submission.Termination := by
  intro hash program input
  cases program with
  | keygen => exact ShrincsKeygenBounds.termination hash input
  | sign => exact sign hash input
  | verify => exact ShrincsVerificationCycles.verification_termination hash input

end ShrincsGolfCandidate.ShrincsMachineResources
#print axioms ShrincsGolfCandidate.ShrincsMachineResources.block_bounds
#print axioms ShrincsGolfCandidate.ShrincsMachineResources.termination
