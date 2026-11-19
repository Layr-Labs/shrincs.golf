import ShrincsGolfCandidate.ShrincsKeygenBounds
import ShrincsGolfCandidate.ShrincsVerificationCycles
import ShrincsGolfCandidate.ShrincsSigningBounds
import ShrincsGolfCandidate.ShrincsCertification

/-! Universal resource bounds for all three compiled programs. -/
namespace ShrincsGolfCandidate.ShrincsMachineResources
open ShrincsGolf

theorem block_bounds :
    ShrincsCertification.BlockBounds ShrincsMachine.submission ShrincsContract.blockLimit := by
  intro hash program input
  cases program with
  | keygen => exact ShrincsKeygenBounds.compression_bound hash input
  | sign => exact ShrincsSigningBounds.compression_bound hash input
  | verify => exact Nat.le_trans (ShrincsVerificationCycles.run_bounds hash input).2 (by decide)

theorem termination :
    ShrincsMachine.submission.Termination := by
  intro hash program input
  cases program with
  | keygen => exact ShrincsKeygenBounds.termination hash input
  | sign => exact ShrincsSigningBounds.termination hash input
  | verify => exact ShrincsVerificationCycles.verification_termination hash input

end ShrincsGolfCandidate.ShrincsMachineResources
#print axioms ShrincsGolfCandidate.ShrincsMachineResources.block_bounds
#print axioms ShrincsGolfCandidate.ShrincsMachineResources.termination
