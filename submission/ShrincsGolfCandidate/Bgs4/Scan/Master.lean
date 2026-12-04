import ShrincsGolfCandidate.Bgs4.Scan.BudgetTransfer
import ShrincsGolfCandidate.Bgs4.Scan.Completeness
import ShrincsGolfCandidate.Bgs4.Scan.Security
import ShrincsGolfCandidate.Bgs4.Machine.BuildTree
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
import ShrincsGolfCandidate.Bgs4.Machine.SignProof

/-!
# Certificate assembly for the 2,996-byte scan submission

Same shape as the 2,997-byte `CompactMaster`, with the ideal programs `ScanSpec.programs`
(packed signer, scanning verifier) and the scan security theorem.
-/

namespace ShrincsGolfCandidate.Bgs4.ScanMaster
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4.Scheme Security.FiniteTable
open Machine.Images Machine.BuildTree Machine.SignProof Machine.VerifyProof Machine.CompactContracts

theorem output (sg : Pack) (vf : Unpack) : ScanBudgetTransfer.Output := by
  intro h p input
  cases p with
  | keygen => exact keygen_output h input
  | sign => exact sign_output_of_pack sg h input
  | verify => exact verify_output_of_unpack vf h input

theorem counts (sg : Pack) (vf : Unpack) : ScanBudgetTransfer.Counts := by
  intro h p input
  cases p with
  | keygen => exact keygen_compressions h input
  | sign => exact sign_compressions_of_pack sg h input
  | verify => exact verify_compressions_of_unpack vf h input

theorem queries (sg : Pack) (vf : Unpack) (h : Hash) (p : Program) (input : Input ScanSpec.sizes p) :
    calls h (ScanSpec.programs p input) ≤ calls h (shortSubmission.run p input) := by
  cases p with
  | keygen => exact keygen_calls h input
  | sign => exact sign_calls_of_pack sg h input
  | verify => exact verify_calls_of_unpack vf h input

theorem completeness (sg : Pack) (vf : Unpack) : shortSubmission.Completeness :=
  ScanSpec.completeness_of_outputs _ _ (output sg vf)

theorem compressionBudgets (sg : Pack) (vf : Unpack) : shortSubmission.CompressionBudgets :=
  ScanBudgetTransfer.budgets (output sg vf) (counts sg vf)

theorem security (sg : Pack) (vf : Unpack) : shortSubmission.Security :=
  security_of_ideal (ideal := ScanSpec.programs) ScanSecurity.ideal_secure (output sg vf) (queries sg vf)

theorem termination (sg : Pack) (vf : Unpack) : shortSubmission.Termination := by
  intro h p input
  cases p with
  | keygen => exact keygen_termination h input
  | sign => exact sign_termination_of_pack sg h input
  | verify => exact verify_termination_of_unpack vf h input

theorem certificateOf (sg : Pack) (vf : Unpack) : ShrincsGolf.Certificate shortSubmission 599200 where
  admission := shortAdmission
  completeness := completeness sg vf
  compressionBudgets := compressionBudgets sg vf
  verificationCycles := verify_cycles_of_unpack vf
  verificationCycleLimit := by decide
  verificationCompressionLimit := verify_compressionLimit_of_unpack vf
  security := security sg vf
  termination := termination sg vf

end ShrincsGolfCandidate.Bgs4.ScanMaster
