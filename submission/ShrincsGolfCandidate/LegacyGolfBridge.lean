import ShrincsGolfCandidate.LegacyGolf

/-!
# Transfer from historical pricing to the trusted interpreter

The historical interpreter follows exactly the same oracle queries and machine
states. Its only difference is an additional 170 cycles per compression. These
equalities are equalities of oracle computations, so they preserve the complete
query transcript, including adaptive queries and repeated inputs.
-/

namespace LegacyGolf
open OracleComp OracleSpec

/-- Add the historical price difference without changing observable execution. -/
def inflateExecution (result : ShrincsGolf.Riscv.Execution) : ShrincsGolf.Riscv.Execution :=
  { result with cycles := result.cycles + 170 * result.compressions }

@[simp] theorem inflateExecution_exit (result : ShrincsGolf.Riscv.Execution) :
    (inflateExecution result).exit = result.exit := rfl

@[simp] theorem inflateExecution_state (result : ShrincsGolf.Riscv.Execution) :
    (inflateExecution result).state = result.state := rfl

@[simp] theorem inflateExecution_compressions (result : ShrincsGolf.Riscv.Execution) :
    (inflateExecution result).compressions = result.compressions := rfl

@[simp] theorem inflateExecution_cycles (result : ShrincsGolf.Riscv.Execution) :
    (inflateExecution result).cycles = result.cycles + 170 * result.compressions := rfl

theorem inflateExecution_charge (result : ShrincsGolf.Riscv.Execution) (cycles blocks : Nat) :
    inflateExecution (result.charge cycles blocks) =
      (inflateExecution result).charge (cycles + 170 * blocks) blocks := by
  cases result
  simp [inflateExecution, ShrincsGolf.Riscv.Execution.charge, Nat.mul_add,
    Nat.add_assoc, Nat.add_left_comm]

theorem Riscv.execute_eq_current (image : ShrincsGolf.Riscv.Image) (fuel : Nat)
    (state : RiscvZkvm.Rv64.MachineState) :
    Riscv.execute image fuel state =
      inflateExecution <$> ShrincsGolf.Riscv.execute image fuel state := by
  induction fuel generalizing state with
  | zero =>
      simp [Riscv.execute, ShrincsGolf.Riscv.execute, inflateExecution]
  | succ fuel ih =>
      simp only [Riscv.execute, ShrincsGolf.Riscv.execute]
      split
      · simp_all [inflateExecution]
      · split
        · simp_all [map_eq_bind_pure_comp,
            inflateExecution, ShrincsGolf.Riscv.Execution.charge,
            ORACLE_QUERY_RISCV_CYCLES, ShrincsGolf.ORACLE_QUERY_RISCV_CYCLES,
            Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          simp only [← Nat.add_mul]
        · split <;> simp_all [inflateExecution]
      · split
        · simp_all [inflateExecution]
        · simp_all [map_eq_bind_pure_comp,
            inflateExecution, ShrincsGolf.Riscv.Execution.charge,
            Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The analogous price transformation after extracting a program's output. -/
def inflateRunResult {α : Type} (result : ShrincsGolf.RunResult α) : ShrincsGolf.RunResult α :=
  { result with cycles := result.cycles + 170 * result.compressions }

@[simp] theorem inflateRunResult_output {α : Type} (result : ShrincsGolf.RunResult α) :
    (inflateRunResult result).output = result.output := rfl

@[simp] theorem inflateRunResult_compressions {α : Type} (result : ShrincsGolf.RunResult α) :
    (inflateRunResult result).compressions = result.compressions := rfl

@[simp] theorem inflateRunResult_cycles {α : Type} (result : ShrincsGolf.RunResult α) :
    (inflateRunResult result).cycles = result.cycles + 170 * result.compressions := rfl

theorem Submission.run_eq_current (submission : ShrincsGolf.Submission)
    (program : ShrincsGolf.Program) (input : ShrincsGolf.Input submission.sizes program) :
    Submission.run submission program input =
      inflateRunResult <$> ShrincsGolf.Submission.run submission program input := by
  simp only [Submission.run, ShrincsGolf.Submission.run, Riscv.execute_eq_current]
  simp [map_eq_bind_pure_comp, inflateExecution, inflateRunResult]

theorem Riscv.eval_execute_eq_current (hash : ShrincsGolf.Hash)
    (image : ShrincsGolf.Riscv.Image) (fuel : Nat) (state : RiscvZkvm.Rv64.MachineState) :
    evalWithAnswerFn hash (Riscv.execute image fuel state) =
      inflateExecution (evalWithAnswerFn hash (ShrincsGolf.Riscv.execute image fuel state)) := by
  rw [Riscv.execute_eq_current]
  simp [map_eq_bind_pure_comp, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem Submission.eval_run_eq_current (hash : ShrincsGolf.Hash)
    (submission : ShrincsGolf.Submission) (program : ShrincsGolf.Program)
    (input : ShrincsGolf.Input submission.sizes program) :
    evalWithAnswerFn hash (Submission.run submission program input) =
      inflateRunResult
        (evalWithAnswerFn hash (ShrincsGolf.Submission.run submission program input)) := by
  rw [Submission.run_eq_current]
  simp [map_eq_bind_pure_comp, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem Submission.eval_run_cycles (hash : ShrincsGolf.Hash)
    (submission : ShrincsGolf.Submission) (program : ShrincsGolf.Program)
    (input : ShrincsGolf.Input submission.sizes program) :
    (evalWithAnswerFn hash (Submission.run submission program input)).cycles =
      (evalWithAnswerFn hash (ShrincsGolf.Submission.run submission program input)).cycles +
        170 * (evalWithAnswerFn hash
          (ShrincsGolf.Submission.run submission program input)).compressions := by
  rw [Submission.eval_run_eq_current]
  rfl

theorem Submission.eval_run_compressions (hash : ShrincsGolf.Hash)
    (submission : ShrincsGolf.Submission) (program : ShrincsGolf.Program)
    (input : ShrincsGolf.Input submission.sizes program) :
    (evalWithAnswerFn hash (Submission.run submission program input)).compressions =
      (evalWithAnswerFn hash (ShrincsGolf.Submission.run submission program input)).compressions := by
  rw [Submission.eval_run_eq_current]
  rfl

theorem Submission.eval_run_output (hash : ShrincsGolf.Hash)
    (submission : ShrincsGolf.Submission) (program : ShrincsGolf.Program)
    (input : ShrincsGolf.Input submission.sizes program) :
    (evalWithAnswerFn hash (Submission.run submission program input)).output =
      (evalWithAnswerFn hash (ShrincsGolf.Submission.run submission program input)).output := by
  rw [Submission.eval_run_eq_current]
  rfl

end LegacyGolf

#print axioms LegacyGolf.Riscv.execute_eq_current
#print axioms LegacyGolf.Submission.run_eq_current
