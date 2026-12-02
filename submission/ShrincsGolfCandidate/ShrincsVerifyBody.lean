import ShrincsGolfCandidate.ShrincsHypertreeEntry

/-! Execution of the loaded verifier through the final root comparison entry. -/
namespace ShrincsGolfCandidate.ShrincsVerifyBody
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def forsStart (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) : MachineState :=
  ShrincsForsLoopSetup.loopStart hash message pk sig

def forsTrace (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) : ShrincsForsAuthCost.Trace :=
  ShrincsForsLoopExecution.run hash 10 0 (forsStart hash message pk sig)

def hypertreeTrace (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) : ShrincsWotsOuterLoop.Trace :=
  ShrincsHypertreeEntry.trace hash (ShrincsForsExecution.result hash (forsStart hash message pk sig))

theorem execute_body (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) (fuel : Nat) :
    let f := forsTrace hash message pk sig
    let t := hypertreeTrace hash message pk sig
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+2364978)
      (ShrincsLoadedInputs.loaded message pk sig)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+145080-f.steps+2216150-t.steps) t.state)).charge
        (f.cycles+t.cycles+5276) (145+t.blocks) := by
  dsimp only
  rw [show fuel+2364978 = (fuel+2216160)+148818 by omega,
    ShrincsForsLoopSetup.execute_loaded hash message pk sig (fuel+2216160)]
  have hf := ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+2216160+145080-(forsTrace hash message pk sig).steps)
    (ShrincsForsExecution.result hash (forsStart hash message pk sig)))).charge
      ((forsTrace hash message pk sig).cycles+5266) 145 = _
  have hf' : (forsTrace hash message pk sig).steps ≤ 145080 := hf.1
  rw [show fuel+2216160+145080-(forsTrace hash message pk sig).steps =
    (fuel+145080-(forsTrace hash message pk sig).steps)+2216160 by omega]
  rw [ShrincsHypertreeEntry.execute_hypertree hash
    (ShrincsForsExecution.result hash (forsStart hash message pk sig))
    (ShrincsForsRootsReturn.return_pc _ _) (ShrincsForsRootsReturn.return_stack _ _), charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+145080-(forsTrace hash message pk sig).steps+2216150-(hypertreeTrace hash message pk sig).steps)
    (hypertreeTrace hash message pk sig).state)).charge
      ((forsTrace hash message pk sig).cycles+5266+(10+(hypertreeTrace hash message pk sig).cycles))
      (145+(hypertreeTrace hash message pk sig).blocks) = _
  rw [show (forsTrace hash message pk sig).cycles+5266+(10+(hypertreeTrace hash message pk sig).cycles) =
    (forsTrace hash message pk sig).cycles+(hypertreeTrace hash message pk sig).cycles+5276 by omega]

theorem exit_pc (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    (hypertreeTrace hash message pk sig).state.pc = 5688 :=
  ShrincsHypertreeEntry.exit_pc hash _

theorem bounds (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    let f := forsTrace hash message pk sig
    let t := hypertreeTrace hash message pk sig
    f.steps+t.steps+3748 ≤ 2364978 ∧ f.cycles+t.cycles+5276 ≤ 3229688 ∧
      145+t.blocks ≤ 2865 := by
  dsimp only
  have hf := ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)
  change (forsTrace hash message pk sig).steps ≤ 145080 ∧
    (forsTrace hash message pk sig).cycles ≤ 186940 at hf
  have ht := ShrincsHypertreeEntry.bounds hash (ShrincsForsExecution.result hash (forsStart hash message pk sig))
  change (hypertreeTrace hash message pk sig).steps+10 ≤ 2216160 ∧
    (hypertreeTrace hash message pk sig).cycles+10 ≤ 3029485 ∧
    (hypertreeTrace hash message pk sig).blocks ≤ 2720 at ht
  exact ⟨by omega, by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsVerifyBody
#print axioms ShrincsGolfCandidate.ShrincsVerifyBody.execute_body
#print axioms ShrincsGolfCandidate.ShrincsVerifyBody.bounds
