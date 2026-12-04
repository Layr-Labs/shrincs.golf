import ShrincsGolf
import ShrincsGolfCandidate.Wct5.Machine.Images
import ShrincsGolfCandidate.Wct5.Budgets
import ShrincsGolfCandidate.Wct5.Security.FiniteTable
import ShrincsGolfCandidate.Wct5.Security.BlindBound
import ShrincsGolfCandidate.Wct5.Machine.BuildTree
import ShrincsGolfCandidate.Wct5.Machine.VerifyProof
import ShrincsGolfCandidate.Wct5.Machine.SignProof

/-!
# WCT5-H43 Heterogeneous Final Certificate Assembly (`S = 3436` B, `A = 7508` B, `C = 687200`)

Combines:
- `Images.admission`
- `Budgets.submission_completeness` and `Budgets.submission_compressionBudgets`
- `VerifyProof.verify_cycles`, `VerifyProof.verify_compressionLimit`, and `C ≤ S * 200`
- `FiniteTable.submission_security_of_ideal BlindGame.ideal_secure`
- `BuildTree.keygen_*`, `SignProof.sign_*`, and `VerifyProof.verify_*`
into `certificate : ShrincsGolf.Certificate submission 687200`.
-/

namespace ShrincsGolfCandidate.Wct5.Certificate

open ShrincsGolf
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Budgets
open ShrincsGolfCandidate.Wct5.Security.FiniteTable
open ShrincsGolfCandidate.Wct5.Security.BlindBound
open ShrincsGolfCandidate.Wct5.Machine.BuildTree
open ShrincsGolfCandidate.Wct5.Machine.VerifyProof
open ShrincsGolfCandidate.Wct5.Machine.SignProof

theorem output_refines : OutputRefines := by
  intro h p input
  cases p with
  | keygen => exact keygen_output h input
  | sign   => exact sign_output h input
  | verify => exact verify_output h input

theorem comp_refines : CompRefines := by
  intro h p input
  cases p with
  | keygen => exact keygen_compressions h input
  | sign   => exact sign_compressions h input
  | verify => exact verify_compressions h input

theorem calls_dom :
    ∀ (h : Hash) (p : Program) (input : Input submission.sizes p),
      calls h (idealProgram p input) ≤ calls h (submission.run p input) := by
  intro h p input
  cases p with
  | keygen => exact keygen_calls h input
  | sign   => exact sign_calls h input
  | verify => exact verify_calls h input

theorem termination : submission.Termination := by
  intro h p input
  cases p with
  | keygen => exact keygen_termination h input
  | sign   => exact sign_termination h input
  | verify => exact verify_termination h input

theorem security : submission.Security :=
  submission_security_of_ideal ideal_secure output_refines calls_dom

theorem certificate : ShrincsGolf.Certificate submission 687200 where
  admission := admission
  completeness := submission_completeness output_refines
  compressionBudgets := submission_compressionBudgets output_refines comp_refines
  verificationCycles := verify_cycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := verify_compressionLimit
  security := security
  termination := termination

end ShrincsGolfCandidate.Wct5.Certificate
