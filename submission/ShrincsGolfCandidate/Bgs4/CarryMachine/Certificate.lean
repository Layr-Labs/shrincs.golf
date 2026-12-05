import ShrincsGolfCandidate.Bgs4.CarryMachine.PublicCompleteness
import ShrincsGolfCandidate.Bgs4.CarryMachine.PublicVerifyLimit
import ShrincsGolfCandidate.Bgs4.CarryGame.IdealSecure
import ShrincsGolfCandidate.Bgs4.CarryPublicSecure

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.Certificate
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open PublicImages (submission)
open ShrincsGolfCandidate.Bgs4.CarryPublicScheme (publicProgram)
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem output_refines : PublicBudgets.OutputRefines := by
  intro h p input
  cases p with
  | keygen => exact PublicRefinement.keygen_output h input
  | sign => exact PublicRefinement.sign_output h input
  | verify => exact PublicRefinement.verify_output h input

theorem comp_refines : PublicBudgets.CompRefines := by
  intro h p input
  cases p with
  | keygen => exact PublicRefinement.keygen_compressions h input
  | sign => exact PublicRefinement.sign_compressions h input
  | verify => exact PublicRefinement.verify_compressions h input

theorem calls_dom : ∀ (h : Hash) (p : Program) (input : Input submission.sizes p),
    calls h (publicProgram p input) ≤ calls h (submission.run p input) := by
  intro h p input
  cases p with
  | keygen => exact PublicRefinement.keygen_calls h input
  | sign => exact PublicRefinement.sign_calls h input
  | verify => exact PublicRefinement.verify_calls h input

theorem termination : submission.Termination := by
  intro h p input
  cases p with
  | keygen => exact PublicRefinement.keygen_termination h input
  | sign => exact PublicRefinement.sign_termination h input
  | verify => exact PublicRefinement.verify_termination h input

theorem certificate : ShrincsGolf.Certificate submission 578200 where
  admission := PublicImages.admission
  completeness := PublicCompleteness.completeness output_refines
  compressionBudgets := PublicBudgets.submission_compressionBudgets output_refines comp_refines
  verificationCycles := PublicRefinement.verify_cycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := PublicVerifyLimit.compressionLimit
  security := Security.FiniteTable.security_of_ideal
    (CarryPublicSecure.publicSecure CarryGame.FinalAssembly.ideal_secure) output_refines calls_dom
  termination := termination

end ShrincsGolfCandidate.Bgs4.CarryMachine.Certificate
