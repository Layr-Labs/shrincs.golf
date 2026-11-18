import ShrincsGolfCandidate.ShrincsKeygenTerminal

/-! Universal key-generation resource bounds for the compiled submission. -/
namespace ShrincsGolfCandidate.ShrincsKeygenBounds
open ShrincsGolf ShrincsGolf.Riscv ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000

theorem execution (hash : Hash) (sk : SecretKey) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage CYCLE_LIMIT
      (initialState ShrincsMachine.submission .keygen sk)) =
      ShrincsKeygenTerminal.result hash (initialState ShrincsMachine.submission .keygen sk) := by
  have h := ShrincsKeygenTerminal.execute_loaded hash sk (CYCLE_LIMIT-236613127)
  rw [Nat.sub_add_cancel (by decide : 236613127 ≤ CYCLE_LIMIT)] at h
  exact h

private theorem run_cycles (hash : Hash) (sub : Submission) (p : Program) (input : Input sub.sizes p) :
    (evalWithAnswerFn hash (sub.run p input)).cycles =
      (evalWithAnswerFn hash (execute (sub.image p) CYCLE_LIMIT (initialState sub p input))).cycles := by
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem run_blocks (hash : Hash) (sub : Submission) (p : Program) (input : Input sub.sizes p) :
    (evalWithAnswerFn hash (sub.run p input)).compressions =
      (evalWithAnswerFn hash (execute (sub.image p) CYCLE_LIMIT (initialState sub p input))).compressions := by
  simp only [Submission.run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem execution_counts (hash : Hash) (sk : SecretKey) :
    (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage CYCLE_LIMIT
      (initialState ShrincsMachine.submission .keygen sk))).cycles = 324030684 ∧
    (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage CYCLE_LIMIT
      (initialState ShrincsMachine.submission .keygen sk))).compressions = 292351 :=
  ⟨congrArg (fun e : Execution => e.cycles) (execution hash sk),
    congrArg (fun e : Execution => e.compressions) (execution hash sk)⟩

theorem run_counts (hash : Hash) (sk : SecretKey) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .keygen sk)).cycles = 324030684 ∧
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .keygen sk)).compressions = 292351 :=
  ⟨(run_cycles hash ShrincsMachine.submission .keygen sk).trans (execution_counts hash sk).1,
    (run_blocks hash ShrincsMachine.submission .keygen sk).trans (execution_counts hash sk).2⟩

theorem compression_bound (hash : Hash) (sk : SecretKey) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .keygen sk)).compressions ≤
      ShrincsContract.blockLimit .keygen := by
  rw [(run_counts hash sk).2]
  decide

theorem termination (hash : Hash) (sk : SecretKey) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  rw [(run_counts hash sk).1]
  decide

end ShrincsGolfCandidate.ShrincsKeygenBounds
#print axioms ShrincsGolfCandidate.ShrincsKeygenBounds.compression_bound
#print axioms ShrincsGolfCandidate.ShrincsKeygenBounds.termination
