import ShrincsGolfCandidate.M167_2832.SmallKeygen.Refinement
import ShrincsGolfCandidate.M167_2832.SmallKeygen.Accounting
import ShrincsGolfCandidate.M167_2832.SecFinish
import ShrincsGolfCandidate.M167_2832.SplitFinal
import ShrincsGolfCandidate.M167_2832.Machine.SignProof
import ShrincsGolfCandidate.M167_2832.Machine.VerifyProof

/-! The full certificate: the three programs match the scheme, so the security and budget proofs apply to them. -/

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Base (hashCalls hashCalls_bind hashCalls_pure)
open ShrincsGolfCandidate.M167_2832.Machine.Images (m167Layout)
open ShrincsGolfCandidate.M167_2832.Budgets (OutputRefines CompRefines compBlocks_map)
open ShrincsGolfCandidate.M167_2832.SecTransfer (calls calls_map CallsDom)
open ShrincsGolfCandidate.M167_2832.Machine.SignProof (sign_execSim sign_output sign_compBlocks sign_cycles)
open ShrincsGolfCandidate.M167_2832.Machine.VerifyProof
  (verify_output verify_compressions_eq verify_cycles verify_hashCalls)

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

private theorem keygen_value (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (compactSubmission.run .keygen sk)).output =
      evalWithAnswerFn h (some <$> Scheme.keygenIdeal sk) := by
  rw [keygen_output, evalWithAnswerFn_map]
  exact (depthFirst_profile h sk).1

private theorem outputs : OutputRefines m167Layout compactImages := by
  intro h p input
  cases p with
  | keygen => exact keygen_value h input
  | sign => exact sign_output h input.1 input.2
  | verify => exact verify_output h input.1 input.2.1 input.2.2

private theorem blocks : CompRefines m167Layout compactImages := by
  intro h p input
  cases p with
  | keygen =>
    have run := run_blocks compactSubmission .keygen input h
    rw [show compactSubmission.image .keygen = compactImage from rfl] at run
    exact run.trans (((keygen_execSim input).eval h).2.2.1.trans ((depthFirst_profile h input).2.1.trans
      ((Machine.Base.compBlocks_map h some (Scheme.keygenIdeal input)).trans (Scheme.compBlocks_keygenIdeal h input)).symm))
  | sign => exact sign_compBlocks h input.1 input.2
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    change (evalWithAnswerFn h (Machine.Images.submission.run .verify (msg, pk, raw))).compressions =
      Scheme.compBlocks h ((fun ok => if ok then some () else none) <$> Scheme.verifyIdeal pk msg raw)
    rw [verify_compressions_eq h msg pk raw, compBlocks_map]

private theorem callsDom : CallsDom m167Layout compactImages := by
  intro h p input
  cases p with
  | keygen =>
    have run := run_calls compactSubmission .keygen input h
    rw [show compactSubmission.image .keygen = compactImage from rfl] at run
    change calls h (some <$> Scheme.keygenIdeal input) ≤ hashCalls h (compactSubmission.run .keygen input)
    rw [calls_map]
    exact le_of_eq ((calls_keygenIdeal h input).trans
      (run.trans (((keygen_execSim input).hashCalls_eq h).trans (depthFirst_profile h input).2.2)).symm)
  | sign =>
    rcases input with ⟨sk, msg⟩
    change hashCalls h (Scheme.signIdeal sk msg) ≤ hashCalls h (Machine.Images.submission.run .sign (sk, msg))
    rw [run_calls Machine.Images.submission .sign (sk, msg) h]
    exact le_of_eq ((sign_execSim sk msg).hashCalls_eq h).symm
  | verify =>
    rcases input with ⟨msg, pk, raw⟩
    change calls h ((fun ok => if ok then some () else none) <$> Scheme.verifyIdeal pk msg raw) ≤
      hashCalls h (Machine.Images.submission.run .verify (msg, pk, raw))
    rw [calls_map, verify_hashCalls h msg pk raw]
    exact le_rfl

private theorem cycles : compactSubmission.VerificationCycles 560600 :=
  fun h input => verify_cycles h input.1 input.2.1 input.2.2

private theorem termination : compactSubmission.Termination := by
  intro h p input
  cases p with
  | keygen => exact keygen_termination h input
  | sign => exact sign_cycles h input.1 input.2
  | verify => exact Nat.lt_of_le_of_lt (cycles h input) (by unfold CYCLE_LIMIT; decide)

theorem certificate : ShrincsGolf.Certificate compactSubmission 560600 :=
  SecFinish.m167_certificate_of_machine
    (layout := m167Layout) (image := compactImages) (C := 560600)
    SplitFinal.strongFacts (by decide +kernel) outputs blocks callsDom cycles le_rfl termination

end ShrincsGolfCandidate.M167_2832.SmallKeygen
