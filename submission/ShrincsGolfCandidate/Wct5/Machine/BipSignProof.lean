import ShrincsGolfCandidate.Wct5.Machine.SignProof
import ShrincsGolfCandidate.Wct5.Machine.BipSignFinish

namespace ShrincsGolfCandidate.Wct5.Machine.BipSignProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5 Scheme Security.FiniteTable
open Rv Images Helpers
set_option maxRecDepth 16000

theorem sign_execSim (input : Input bipSubmission.sizes .sign) :
  ExecSim (fun e y blocks _calls =>
    (if e.exit = .success then some (readBuffer e.state LAYOUT_SIG 3423) else none)=y ∧
    e.compressions=blocks ∧ e.cycles<CYCLE_LIMIT)
    (Riscv.execute signImage CYCLE_LIMIT (initialState bipSubmission .sign input))
    (packedIdeal input) := by
  exact finish (initialState bipSubmission .sign input) (signIdeal input) (SignProof.sign_simRun_core input)

private theorem evalWithAnswerFn_run_sign_output (h : Hash) (sub : Submission)
    (input : Input sub.sizes .sign) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))
    (evalWithAnswerFn h (sub.run .sign input)).output =
      if e.exit = .success then some (readOutput sub.sizes sub.layout .sign e.state) else none := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem evalWithAnswerFn_run_sign_compressions (h : Hash) (sub : Submission)
    (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).compressions := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem evalWithAnswerFn_run_sign_cycles (h : Hash) (sub : Submission)
    (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem calls_run_sign (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    calls h (sub.run .sign input) =
      calls h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input)) := by
  unfold Submission.run
  rw [calls_bind, calls_pure, Nat.add_zero]

private theorem calls_eq_hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p = hashCalls h p := rfl

private theorem readOutput_sign_eq (s : MachineState) :
    readOutput bipSubmission.sizes bipSubmission.layout .sign s = readBuffer s LAYOUT_SIG 3423 := rfl

private theorem calls_ideal_sign (h : Hash) (input : Input bipSubmission.sizes .sign) :
    calls h (packedIdeal input) = hashCalls h (packedIdeal input) :=
  calls_eq_hashCalls h (packedIdeal input)

/-! ### Exported `Certificate` Signing Requirements -/

theorem sign_output (h : Hash) (input : Input bipSubmission.sizes .sign) :
    (evalWithAnswerFn h (bipSubmission.run .sign input)).output =
      evalWithAnswerFn h (packedIdeal input) := by
  obtain ⟨hout, _, _⟩ := (sign_execSim input).eval h
  have himg : bipSubmission.image .sign = signImage := rfl
  rw [evalWithAnswerFn_run_sign_output h bipSubmission input, himg, readOutput_sign_eq]
  exact hout

theorem sign_compressions (h : Hash) (input : Input bipSubmission.sizes .sign) :
    (evalWithAnswerFn h (bipSubmission.run .sign input)).compressions =
      compBlocks h (packedIdeal input) := by
  obtain ⟨_, hcomp, _⟩ := (sign_execSim input).eval h
  have himg : bipSubmission.image .sign = signImage := rfl
  rw [evalWithAnswerFn_run_sign_compressions h bipSubmission input, himg]
  exact hcomp

theorem sign_calls (h : Hash) (input : Input bipSubmission.sizes .sign) :
    calls h (packedIdeal input) ≤ calls h (bipSubmission.run .sign input) := by
  rw [calls_ideal_sign, calls_run_sign h bipSubmission input]
  have himg : bipSubmission.image .sign = signImage := rfl
  rw [himg, calls_eq_hashCalls]
  exact le_of_eq ((sign_execSim input).hashCalls_eq h).symm

theorem sign_termination (h : Hash) (input : Input bipSubmission.sizes .sign) :
    (evalWithAnswerFn h (bipSubmission.run .sign input)).cycles < CYCLE_LIMIT := by
  obtain ⟨_, _, hcyc⟩ := (sign_execSim input).eval h
  have himg : bipSubmission.image .sign = signImage := rfl
  rw [evalWithAnswerFn_run_sign_cycles h bipSubmission input, himg]
  exact hcyc

end ShrincsGolfCandidate.Wct5.Machine.BipSignProof
