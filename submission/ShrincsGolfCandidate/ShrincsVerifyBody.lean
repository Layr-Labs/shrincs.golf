import ShrincsGolfCandidate.ShrincsHypertreeEntry

/-! Execution of the loaded verifier through the final root comparison entry. -/
namespace ShrincsGolfCandidate.ShrincsVerifyBody
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def forsStart (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) : MachineState :=
  ShrincsForsLoopSetup.loopStart hash message pk sig

def forsTrace (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) : ShrincsForsAuthCost.Trace :=
  ShrincsForsLoopExecution.run hash 8 0 (forsStart hash message pk sig)

def hypertreeTrace (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) : ShrincsWotsOuterLoop.Trace :=
  ShrincsHypertreeEntry.trace hash (ShrincsForsExecution.result hash (forsStart hash message pk sig))

theorem execute_body (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) (fuel : Nat) :
    let f := forsTrace hash message pk sig
    let t := hypertreeTrace hash message pk sig
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+2356300)
      (ShrincsLoadedInputs.loaded message pk sig)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+142144-f.steps+2211250-t.steps) t.state)).charge
        (f.cycles+t.cycles+4428) (141+t.blocks) := by
  dsimp only
  rw [show fuel+2356300 = (fuel+2211260)+145040 by omega,
    ShrincsForsLoopSetup.execute_loaded hash message pk sig (fuel+2211260)]
  have hf := ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+2211260+142144-(forsTrace hash message pk sig).steps)
    (ShrincsForsExecution.result hash (forsStart hash message pk sig)))).charge
      ((forsTrace hash message pk sig).cycles+4418) 141 = _
  have hf' : (forsTrace hash message pk sig).steps ≤ 142144 := hf.1
  rw [show fuel+2211260+142144-(forsTrace hash message pk sig).steps =
    (fuel+142144-(forsTrace hash message pk sig).steps)+2211260 by omega]
  rw [ShrincsHypertreeEntry.execute_hypertree hash
    (ShrincsForsExecution.result hash (forsStart hash message pk sig))
    (ShrincsForsRootsReturn.return_pc _ _) (ShrincsForsRootsReturn.return_stack _ _), charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+142144-(forsTrace hash message pk sig).steps+2211250-(hypertreeTrace hash message pk sig).steps)
    (hypertreeTrace hash message pk sig).state)).charge
      ((forsTrace hash message pk sig).cycles+4418+(10+(hypertreeTrace hash message pk sig).cycles))
      (141+(hypertreeTrace hash message pk sig).blocks) = _
  rw [show (forsTrace hash message pk sig).cycles+4418+(10+(hypertreeTrace hash message pk sig).cycles) =
    (forsTrace hash message pk sig).cycles+(hypertreeTrace hash message pk sig).cycles+4428 by omega]

theorem exit_pc (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) :
    (hypertreeTrace hash message pk sig).state.pc = 5040 :=
  ShrincsHypertreeEntry.exit_pc hash _

theorem bounds (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) :
    let f := forsTrace hash message pk sig
    let t := hypertreeTrace hash message pk sig
    f.steps+t.steps+2906 ≤ 2356300 ∧ f.cycles+t.cycles+4428 ≤ 3217276 ∧
      141+t.blocks ≤ 2861 := by
  dsimp only
  have hf := ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)
  change (forsTrace hash message pk sig).steps ≤ 142144 ∧
    (forsTrace hash message pk sig).cycles ≤ 182808 at hf
  have ht := ShrincsHypertreeEntry.bounds hash (ShrincsForsExecution.result hash (forsStart hash message pk sig))
  change (hypertreeTrace hash message pk sig).steps+10 ≤ 2211260 ∧
    (hypertreeTrace hash message pk sig).cycles+10 ≤ 3029485 ∧
    (hypertreeTrace hash message pk sig).blocks ≤ 2720 at ht
  exact ⟨by omega, by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsVerifyBody
#print axioms ShrincsGolfCandidate.ShrincsVerifyBody.execute_body
#print axioms ShrincsGolfCandidate.ShrincsVerifyBody.bounds
