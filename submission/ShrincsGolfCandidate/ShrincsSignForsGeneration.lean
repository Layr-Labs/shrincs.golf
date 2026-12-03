import ShrincsGolfCandidate.ShrincsSignForsFirstPath
import ShrincsGolfCandidate.ShrincsSignForsSigningLoop

/-! Execute signing from its entry through all ten FORS signatures. -/
namespace ShrincsGolfCandidate.ShrincsSignForsGeneration
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem initialized (s : MachineState) :
    ShrincsSignForsSigningIteration.Ready 0 (ShrincsSignForsEntry.prepare.res.toState s) :=
  ⟨ShrincsSignForsFirstPath.initialized s,rfl,rfl,rfl,rfl,rfl,rfl⟩

def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignForsSigningLoop.run hash 8 0 (ShrincsSignForsEntry.result hash s)

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1623214587)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s))).charge
        2180876670 1865075 := by
  have h := ShrincsSignForsSigningLoop.execute_ten hash (ShrincsSignForsEntry.result hash s) (initialized _) fuel
  rw [show fuel+1623214587 = (fuel+1387123528)+236091059 by omega,
    ShrincsSignForsEntry.execute_entry, h, charge_charge]
  rfl

theorem result_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 4960 :=
  ShrincsSignForsSigningLoop.exit_pc hash 8 0 _ (by decide) (by decide)

theorem result_stack (hash : Hash) (s : MachineState) : (result hash s).getReg .x2 = 16776128 :=
  ShrincsSignForsSigningLoop.exit_stack hash 8 0 _ (by decide) (by decide)

end ShrincsGolfCandidate.ShrincsSignForsGeneration
#print axioms ShrincsGolfCandidate.ShrincsSignForsGeneration.execute_entry
