import ShrincsGolfCandidate.ShrincsForsReturnAddress
import ShrincsGolfCandidate.ShrincsVerifyReturnAddress

/-! Complete execution of the verifier from contract-loaded inputs to HALT. -/
namespace ShrincsGolfCandidate.ShrincsVerifyTerminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsVerifyBody
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

theorem fors_return (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    (ShrincsForsExecution.result hash (forsStart hash message pk sig)).getMem 16777208#64 = 4104 :=
  (ShrincsForsReturnAddress.result_saved hash _ (ShrincsForsLoopSetup.setup_invariant _)).trans
    (ShrincsVerifyReturnAddress.loop_return hash message pk sig)

def result (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) : Execution :=
  (ShrincsHypertreeTerminal.result hash (ShrincsForsExecution.result hash
    (forsStart hash message pk sig))).charge ((forsTrace hash message pk sig).cycles+6953) 145

theorem execute_loaded (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+2373055)
      (ShrincsLoadedInputs.loaded message pk sig)) = result hash message pk sig := by
  rw [show fuel+2373055 = (fuel+2216240)+156815 by omega,
    ShrincsForsLoopSetup.execute_loaded hash message pk sig (fuel+2216240)]
  have hf : (forsTrace hash message pk sig).steps ≤ 151390 :=
    (ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)).1
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+2216240+151390-(forsTrace hash message pk sig).steps)
    (ShrincsForsExecution.result hash (forsStart hash message pk sig)))).charge
      ((forsTrace hash message pk sig).cycles+6953) 145 = _
  rw [show fuel+2216240+151390-(forsTrace hash message pk sig).steps =
    (fuel+151390-(forsTrace hash message pk sig).steps)+2216240 by omega]
  rw [ShrincsHypertreeTerminal.execute_terminal hash
    (ShrincsForsExecution.result hash (forsStart hash message pk sig))
    (ShrincsForsRootsReturn.return_pc _ _) (ShrincsForsRootsReturn.return_stack _ _)
    (fors_return hash message pk sig)]
  rfl

theorem bounds (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5776) :
    (result hash message pk sig).cycles ≤ 3229768 ∧
    (result hash message pk sig).compressions ≤ 2865 := by
  have hf := ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)
  have ht := ShrincsHypertreeTerminal.result_bounds hash
    (ShrincsForsExecution.result hash (forsStart hash message pk sig))
  change (forsTrace hash message pk sig).steps ≤ 151390 ∧
    (forsTrace hash message pk sig).cycles ≤ 193250 at hf
  change (forsTrace hash message pk sig).cycles+6953+
    (ShrincsHypertreeTerminal.result hash (ShrincsForsExecution.result hash
      (forsStart hash message pk sig))).cycles ≤ 3229768 ∧
    145+(ShrincsHypertreeTerminal.result hash (ShrincsForsExecution.result hash
      (forsStart hash message pk sig))).compressions ≤ 2865
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsVerifyTerminal
#print axioms ShrincsGolfCandidate.ShrincsVerifyTerminal.execute_loaded
#print axioms ShrincsGolfCandidate.ShrincsVerifyTerminal.bounds
