import ShrincsGolfCandidate.ShrincsSigningBounds
/-! Recover the successful output of the signing execution through the generic run interface. -/
namespace ShrincsGolfCandidate.ShrincsSignMachineRunOutput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 65536
set_option maxHeartbeats 500000
private theorem run_output (hash : Hash) (sub : Submission) (p : Program) (input : Input sub.sizes p) :
    (evalWithAnswerFn hash (sub.run p input)).output =
      let e := evalWithAnswerFn hash (execute (sub.image p) CYCLE_LIMIT (initialState sub p input))
      if e.exit = .success then some (readOutput sub.sizes sub.layout p e.state) else none := by
  simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure]

private theorem on_success (hash : Hash) (sub : Submission) (p : Program) (input : Input sub.sizes p)
    (image : Image) (him : sub.image p = image) (e : Execution)
    (he : evalWithAnswerFn hash (execute image CYCLE_LIMIT (initialState sub p input)) = e) (hx : e.exit = .success) :
    (evalWithAnswerFn hash (sub.run p input)).output = some (readOutput sub.sizes sub.layout p e.state) := by
  rw [run_output,him,he,if_pos hx]

private theorem signed (s : MachineState) : readOutput ShrincsMachine.submission.sizes ShrincsMachine.submission.layout .sign s = readBuffer s 224 5776 := rfl

attribute [local irreducible] execute evalWithAnswerFn readBuffer initialState ShrincsMachine.signImage Submission.run

theorem buffer (hash : Hash) (sk : SecretKey) (msg : Message) (v : Bytes 5776)
    (hb : readBuffer (evalWithAnswerFn hash (execute ShrincsMachine.signImage CYCLE_LIMIT
      (initialState ShrincsMachine.submission .sign (sk,msg)))).state 224 5776 = v) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .sign (sk,msg))).output = some v := by
  obtain ⟨e,he,hx,_,_⟩ := ShrincsSigningBounds.execution hash (sk,msg)
  have h := on_success hash ShrincsMachine.submission .sign (sk,msg) ShrincsMachine.signImage rfl e he hx
  rw [he] at hb
  exact h.trans (congrArg some ((signed e.state).trans hb))
end ShrincsGolfCandidate.ShrincsSignMachineRunOutput
#print axioms ShrincsGolfCandidate.ShrincsSignMachineRunOutput.buffer
