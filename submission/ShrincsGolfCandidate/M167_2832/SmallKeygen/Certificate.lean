import ShrincsGolfCandidate.M167_2832.SmallKeygen.Refinement
import ShrincsGolfCandidate.M167_2832.SmallKeygen.Accounting
import ShrincsGolfCandidate.M167_2832.Machine.Refines

/-!
# Compact Keygen Certificate Bridge (`SmallKeygen/Certificate.lean`)

Packages `compactSubmission` (`S = 2812 B`, `C = 562400`, `A = 18140 B`) into a
complete `ShrincsGolf.Certificate compactSubmission 562400`, reusing the proved
`sign` and `verify` machine refinements and replacing only `.keygen` with the
133-instruction (`532 B`) depth-first PIS-2 keygen proof.
-/

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Base (hashCalls hashCalls_bind hashCalls_pure)
open ShrincsGolfCandidate.M167_2832.Machine.Images (m167Layout)
open ShrincsGolfCandidate.M167_2832.Budgets (OutputRefines CompRefines)
open ShrincsGolfCandidate.M167_2832.SecTransfer (CallsDom)

private theorem keygen_value (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (compactSubmission.run .keygen sk)).output =
      evalWithAnswerFn h (some <$> Scheme.keygenIdeal sk) := by
  rw [keygen_output, evalWithAnswerFn_map]
  exact (depthFirst_profile h sk).1

private theorem run_blocks (sub : Submission) (p : Program) (inp : Input sub.sizes p) (h : Hash) :
    (evalWithAnswerFn h (sub.run p inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image p) CYCLE_LIMIT (initialState sub p inp))).compressions := by
  unfold Submission.run
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem run_calls (sub : Submission) (p : Program) (inp : Input sub.sizes p) (h : Hash) :
    hashCalls h (sub.run p inp) =
      hashCalls h (Riscv.execute (sub.image p) CYCLE_LIMIT (initialState sub p inp)) := by
  unfold Submission.run
  rw [hashCalls_bind]
  simp only [hashCalls_pure, Nat.add_zero]

private theorem keygen_blocks (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (compactSubmission.run .keygen sk)).compressions =
      Scheme.compBlocks h (some <$> Scheme.keygenIdeal sk) := by
  have run := run_blocks compactSubmission .keygen sk h
  rw [show compactSubmission.image .keygen = compactImage from rfl] at run
  exact run.trans (((keygen_execSim sk).eval h).2.2.1.trans ((depthFirst_profile h sk).2.1.trans
    ((Budgets.compBlocks_map h some (Scheme.keygenIdeal sk)).trans (Scheme.compBlocks_keygenIdeal h sk)).symm))

private theorem keygen_same_calls (h : Hash) (sk : SecretKey) :
    hashCalls h (Machine.Images.submission.run .keygen sk) = hashCalls h (compactSubmission.run .keygen sk) := by
  have run := run_calls compactSubmission .keygen sk h
  rw [show compactSubmission.image .keygen = compactImage from rfl] at run
  exact (Machine.KeygenProof.keygen_calls h sk).trans
    (run.trans (((keygen_execSim sk).hashCalls_eq h).trans (depthFirst_profile h sk).2.2)).symm

private theorem outputs : OutputRefines m167Layout compactImages := by
  intro h p input
  cases p with
  | keygen => exact keygen_value h input
  | sign => exact Machine.Refines.output_refines h .sign input
  | verify => exact Machine.Refines.output_refines h .verify input

private theorem blocks : CompRefines m167Layout compactImages := by
  intro h p input
  cases p with
  | keygen => exact keygen_blocks h input
  | sign => exact Machine.Refines.comp_refines h .sign input
  | verify => exact Machine.Refines.comp_refines h .verify input

private theorem calls : CallsDom m167Layout compactImages := by
  intro h p input
  cases p with
  | keygen =>
    have old := Machine.Refines.calls_dom h .keygen input
    exact le_trans old (le_of_eq (keygen_same_calls h input))
  | sign => exact Machine.Refines.calls_dom h .sign input
  | verify => exact Machine.Refines.calls_dom h .verify input

private theorem termination : compactSubmission.Termination := by
  intro h p input
  cases p with
  | keygen => exact keygen_termination h input
  | sign => exact Machine.Refines.termination h .sign input
  | verify => exact Machine.Refines.termination h .verify input

set_option maxRecDepth 8000 in
theorem compactAdmission : compactSubmission.Admission := by decide +kernel

theorem certificate : ShrincsGolf.Certificate compactSubmission 562400 :=
  SecFinish.m167_certificate_of_machine
    (layout := m167Layout) (image := compactImages) (C := 562400)
    PairDPSummary.pairLoHyp_m167
    compactAdmission outputs blocks calls
    (fun h inp => Machine.Refines.verification_cycles h inp) le_rfl termination

end ShrincsGolfCandidate.M167_2832.SmallKeygen
