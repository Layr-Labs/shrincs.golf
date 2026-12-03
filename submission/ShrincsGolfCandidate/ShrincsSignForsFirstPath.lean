import ShrincsGolfCandidate.ShrincsSignForsEntry
import ShrincsGolfCandidate.ShrincsSignForsSiblingLoop

/-! Execute signing from entry through the first complete FORS authentication path. -/
namespace ShrincsGolfCandidate.ShrincsSignForsFirstPath
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem initialized (s : MachineState) :
    ShrincsSignForsSiblingIteration.Invariant 0 0 (ShrincsSignForsEntry.prepare.res.toState s) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro _
  rfl

def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignForsSiblingLoop.run hash 0 16 0 (ShrincsSignForsEntry.result hash s)

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+409480678)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s))).charge
        555679571 488944 := by
  have h := ShrincsSignForsSiblingLoop.execute_thirteen hash 0
    (ShrincsSignForsEntry.result hash s) (initialized _) fuel
  rw [show fuel+409480678 = (fuel+173389619)+236091059 by omega,
    ShrincsSignForsEntry.execute_entry,
    h, charge_charge]
  rfl

theorem result_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 4892 :=
  ShrincsSignForsSiblingLoop.exit_pc hash 0 _ (initialized _)

theorem result_invariant (hash : Hash) (s : MachineState) :
    ShrincsSignForsSiblingIteration.Invariant 0 16 (result hash s) :=
  ShrincsSignForsSiblingLoop.end_invariant hash 0 16 0 _ (by decide) (initialized _)

end ShrincsGolfCandidate.ShrincsSignForsFirstPath
#print axioms ShrincsGolfCandidate.ShrincsSignForsFirstPath.execute_entry
