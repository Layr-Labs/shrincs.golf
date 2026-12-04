import ShrincsGolf
import ShrincsGolfCandidate.Bgs4.Machine.Images
import ShrincsGolfCandidate.Bgs4.Budgets
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.Security.BlindBound
import ShrincsGolfCandidate.Bgs4.Machine.BuildTree
import ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
import ShrincsGolfCandidate.Bgs4.Machine.SignProof

/-!
# Bgs4-S1 (`Bgs4_S1_H37_b0_2998`) Final Certificate Assembly (`S = 2998` B, `A = 8608` B, `C = 599600`)

Combines:
- `Images.admission`
- `Budgets.submission_completeness` and `Budgets.submission_compressionBudgets`
- `VerifyProof.verify_cycles`, `VerifyProof.verify_compressionLimit`, and `C ≤ S * 200`
- `FiniteTable.submission_security_of_ideal BlindBound.ideal_secure`
- `BuildTree.keygen_*`, `SignProof.sign_*`, and `VerifyProof.verify_*`
into `certificate : ShrincsGolf.Certificate submission 599600`.
-/

namespace ShrincsGolfCandidate.Bgs4.Certificate

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Budgets
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.Security.BlindBound
open ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
open ShrincsGolfCandidate.Bgs4.Machine.SignProof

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

theorem certificate : ShrincsGolf.Certificate submission 599600 where
  admission := admission
  completeness := submission_completeness output_refines
  compressionBudgets := submission_compressionBudgets output_refines comp_refines
  verificationCycles := verify_cycles
  verificationCycleLimit := by decide
  verificationCompressionLimit := verify_compressionLimit
  security := security
  termination := termination

end ShrincsGolfCandidate.Bgs4.Certificate
