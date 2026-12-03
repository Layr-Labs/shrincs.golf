import ShrincsGolfCandidate.ShrincsForsReturnAddress
import ShrincsGolfCandidate.ShrincsVerifyReturnAddress

/-! Complete execution of the verifier from contract-loaded inputs to HALT. -/
namespace ShrincsGolfCandidate.ShrincsVerifyTerminal
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsVerifyBody
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

theorem fors_return (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) :
    (ShrincsForsExecution.result hash (forsStart hash message pk sig)).getMem 16777208#64 = 4104 :=
  (ShrincsForsReturnAddress.result_saved hash _ (ShrincsForsLoopSetup.setup_invariant _)).trans
    (ShrincsVerifyReturnAddress.loop_return hash message pk sig)

def result (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) : Execution :=
  (ShrincsHypertreeTerminal.result hash (ShrincsForsExecution.result hash
    (forsStart hash message pk sig))).charge ((forsTrace hash message pk sig).cycles+4983) 141

theorem execute_loaded (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+2356888)
      (ShrincsLoadedInputs.loaded message pk sig)) = result hash message pk sig := by
  rw [show fuel+2356888 = (fuel+2211283)+145605 by omega,
    ShrincsForsLoopSetup.execute_loaded hash message pk sig (fuel+2211283)]
  have hf : (forsTrace hash message pk sig).steps ≤ 142144 :=
    (ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)).1
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+2211283+142144-(forsTrace hash message pk sig).steps)
    (ShrincsForsExecution.result hash (forsStart hash message pk sig)))).charge
      ((forsTrace hash message pk sig).cycles+4983) 141 = _
  rw [show fuel+2211283+142144-(forsTrace hash message pk sig).steps =
    (fuel+142144-(forsTrace hash message pk sig).steps)+2211283 by omega]
  rw [ShrincsHypertreeTerminal.execute_terminal hash
    (ShrincsForsExecution.result hash (forsStart hash message pk sig))
    (ShrincsForsRootsReturn.return_pc _ _) (ShrincsForsRootsReturn.return_stack _ _)
    (fors_return hash message pk sig)]
  rfl

theorem bounds (hash : Hash) (message : Message) (pk : PublicKey) (sig : Bytes 5712) :
    (result hash message pk sig).cycles ≤ 3217356 ∧
    (result hash message pk sig).compressions ≤ 2861 := by
  have hf := ShrincsForsLoopExecution.ten_bounds hash (forsStart hash message pk sig)
  have ht := ShrincsHypertreeTerminal.result_bounds hash
    (ShrincsForsExecution.result hash (forsStart hash message pk sig))
  change (forsTrace hash message pk sig).steps ≤ 142144 ∧
    (forsTrace hash message pk sig).cycles ≤ 182808 at hf
  change (forsTrace hash message pk sig).cycles+4983+
    (ShrincsHypertreeTerminal.result hash (ShrincsForsExecution.result hash
      (forsStart hash message pk sig))).cycles ≤ 3217356 ∧
    141+(ShrincsHypertreeTerminal.result hash (ShrincsForsExecution.result hash
      (forsStart hash message pk sig))).compressions ≤ 2861
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.ShrincsVerifyTerminal
#print axioms ShrincsGolfCandidate.ShrincsVerifyTerminal.execute_loaded
#print axioms ShrincsGolfCandidate.ShrincsVerifyTerminal.bounds
