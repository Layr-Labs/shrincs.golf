import ShrincsGolfCandidate.ShrincsSignForsFirstPath
import ShrincsGolfCandidate.ShrincsSignForsSigningLoop

/-! Execute signing from its entry through all ten FORS signatures. -/
namespace ShrincsGolfCandidate.ShrincsSignForsGeneration
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem initialized (s : MachineState) :
    ShrincsSignForsSigningIteration.Ready 0 (ShrincsSignForsEntry.prepare.res.toState s) :=
  ⟨ShrincsSignForsFirstPath.initialized s,rfl,rfl,rfl,rfl,rfl,rfl⟩

def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignForsSigningLoop.run hash 10 0 (ShrincsSignForsEntry.result hash s)

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+457817370)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s))).charge
        618673575 537965 := by
  have h := ShrincsSignForsSigningLoop.execute_ten hash (ShrincsSignForsEntry.result hash s) (initialized _) fuel
  rw [show fuel+457817370 = (fuel+221195744)+236621626 by omega,
    ShrincsSignForsEntry.execute_entry, h, charge_charge]
  rfl

theorem result_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 5780 :=
  ShrincsSignForsSigningLoop.exit_pc hash 10 0 _ (by decide) (by decide)

theorem result_stack (hash : Hash) (s : MachineState) : (result hash s).getReg .x2 = 16776128 :=
  ShrincsSignForsSigningLoop.exit_stack hash 10 0 _ (by decide) (by decide)

end ShrincsGolfCandidate.ShrincsSignForsGeneration
#print axioms ShrincsGolfCandidate.ShrincsSignForsGeneration.execute_entry
