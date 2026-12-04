import ShrincsGolfCandidate.Bgs4.CompactBudgetTransfer
import ShrincsGolfCandidate.Bgs4.Machine.BuildTree
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
import ShrincsGolfCandidate.Bgs4.Machine.SignProof

namespace ShrincsGolfCandidate.Bgs4.CompactMaster
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4.Scheme Security.FiniteTable
open Machine.Images Machine.BuildTree Machine.SignProof Machine.VerifyProof Machine.CompactContracts

theorem output (sg : Pack) (vf : Unpack) : CompactBudgetTransfer.Output := by
  intro h p input
  cases p with
  | keygen => exact keygen_output h input
  | sign => exact sign_output_of_pack sg h input
  | verify => exact verify_output_of_unpack vf h input

theorem counts (sg : Pack) (vf : Unpack) : CompactBudgetTransfer.Counts := by
  intro h p input
  cases p with
  | keygen => exact keygen_compressions h input
  | sign => exact sign_compressions_of_pack sg h input
  | verify => exact verify_compressions_of_unpack vf h input

theorem queries (sg : Pack) (vf : Unpack) (h : Hash) (p : Program) (input : Input CompactIdeal.sizes p) :
    calls h (CompactIdeal.programs p input) ≤ calls h (shortSubmission.run p input) := by
  cases p with
  | keygen => exact keygen_calls h input
  | sign => exact sign_calls_of_pack sg h input
  | verify => exact verify_calls_of_unpack vf h input

theorem completeness (sg : Pack) (vf : Unpack) (fits : CompactIdeal.GoodFits) : shortSubmission.Completeness :=
  CompactIdeal.completeness_of_outputs _ _ fits (output sg vf)

theorem compressionBudgets (sg : Pack) (vf : Unpack) : shortSubmission.CompressionBudgets :=
  CompactBudgetTransfer.budgets (output sg vf) (counts sg vf)

theorem security (base : IdealSecure (sizes:=bgs4Sizes) idealProgram) (sg : Pack) (vf : Unpack) :
    shortSubmission.Security :=
  security_of_ideal (ideal:=CompactIdeal.programs) (CompactIdeal.ideal_secure base) (output sg vf) (queries sg vf)

theorem termination (sg : Pack) (vf : Unpack) : shortSubmission.Termination := by
  intro h p input
  cases p with
  | keygen => exact keygen_termination h input
  | sign => exact sign_termination_of_pack sg h input
  | verify => exact verify_termination_of_unpack vf h input

theorem certificateOf (base : IdealSecure (sizes:=bgs4Sizes) idealProgram) (sg : Pack) (vf : Unpack)
    (fits : CompactIdeal.GoodFits) : ShrincsGolf.Certificate shortSubmission 596200 where
  admission := shortAdmission
  completeness := completeness sg vf fits
  compressionBudgets := compressionBudgets sg vf
  verificationCycles := verify_cycles_of_unpack vf
  verificationCycleLimit := by decide
  verificationCompressionLimit := verify_compressionLimit_of_unpack vf
  security := security base sg vf
  termination := termination sg vf

end ShrincsGolfCandidate.Bgs4.CompactMaster
