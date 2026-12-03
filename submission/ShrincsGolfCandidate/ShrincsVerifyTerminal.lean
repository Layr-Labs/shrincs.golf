import ShrincsGolfCandidate.ShrincsForsReturnAddress
import ShrincsGolfCandidate.ShrincsVerifyReturnAddress

/-! Complete execution of the verifier from contract-loaded inputs to HALT. -/
namespace ShrincsGolfCandidate.ShrincsVerifyTerminal
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsVerifyBody
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def result (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) : Execution :=
  (ShrincsHypertreeTerminal.result hash (ShrincsForsExecution.result hash
    (forsStart hash message pk sig))).charge ((forsTrace hash message pk sig).cycles+5175) 145

theorem execute_loaded (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+2359731)
      (ShrincsLoadedInputs.loaded message pk sig)) = result hash message pk sig := by
  rw [show fuel+2359731 = (fuel+2211284)+148447 by omega,
    ShrincsForsLoopSetup.execute_loaded hash message pk sig (fuel+2211284)]
  have hf : (forsTrace hash message pk sig).steps ≤ 144800 :=
    (ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)).1
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+2211284+144800-(forsTrace hash message pk sig).steps)
    (ShrincsForsExecution.result hash (forsStart hash message pk sig)))).charge
      ((forsTrace hash message pk sig).cycles+5175) 145 = _
  rw [show fuel+2211284+144800-(forsTrace hash message pk sig).steps =
    (fuel+16+144800-(forsTrace hash message pk sig).steps)+2211268 by omega]
  rw [ShrincsHypertreeTerminal.execute_terminal hash
    (ShrincsForsExecution.result hash (forsStart hash message pk sig))
    (ShrincsForsRootsReturn.return_pc _ _) (ShrincsForsRootsReturn.return_stack _ _)]
  rfl

theorem bounds (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    (result hash message pk sig).cycles ≤ 3229768 ∧
    (result hash message pk sig).compressions ≤ 2865 := by
  have hf := ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)
  have ht := ShrincsHypertreeTerminal.result_bounds hash
    (ShrincsForsExecution.result hash (forsStart hash message pk sig))
  change (forsTrace hash message pk sig).steps ≤ 144800 ∧
    (forsTrace hash message pk sig).cycles ≤ 186660 at hf
  change (forsTrace hash message pk sig).cycles+5175+
    (ShrincsHypertreeTerminal.result hash (ShrincsForsExecution.result hash
      (forsStart hash message pk sig))).cycles ≤ 3229768 ∧
    145+(ShrincsHypertreeTerminal.result hash (ShrincsForsExecution.result hash
      (forsStart hash message pk sig))).compressions ≤ 2865
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsVerifyTerminal
#print axioms ShrincsGolfCandidate.ShrincsVerifyTerminal.execute_loaded
#print axioms ShrincsGolfCandidate.ShrincsVerifyTerminal.bounds
