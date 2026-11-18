import ShrincsGolfCandidate.ShrincsSignOuterLoop
import ShrincsGolfCandidate.ShrincsSignEndpointValues

/-! All WOTS endpoint generation from the signing leaf entry. -/
namespace ShrincsGolfCandidate.ShrincsSignLeafChains
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

theorem initialized (s : MachineState) (depth : Fin 10) :
    ShrincsSignIteration.Invariant depth 0 ((ShrincsSignLeafEntry.setup depth).toState s) := by
  fin_cases depth <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def result (hash : Hash) (depth : Fin 10) (s : MachineState) : MachineState :=
  ShrincsSignOuterLoop.run hash depth 35 0 ((ShrincsSignLeafEntry.setup depth).toState s)

theorem execute_chains (hash : Hash) (depth : Fin 10) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+453095)
      ((ShrincsSignXmssDescent.entry depth 0).toState s 8512)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash depth s))).charge 620535 560 := by
  have hp : ((ShrincsSignLeafEntry.setup depth).toState s).pc = 8940 := by fin_cases depth <;> rfl
  rw [show fuel+453095 = (fuel+453075)+20 by omega,
    (ShrincsSignLeafEntry.setup_steps s depth).execute, evalWithAnswerFn_map,
    ShrincsSignOuterLoop.execute_thirty_five hash depth _ (initialized s depth) hp fuel, charge_charge]
  rfl

theorem exit_pc (hash : Hash) (depth : Fin 10) (s : MachineState) :
    (result hash depth s).pc = 9200 :=
  ShrincsSignOuterLoop.exit_pc hash depth 35 0 _ (by decide) (by decide) (initialized s depth)

theorem final_invariant (hash : Hash) (depth : Fin 10) (s : MachineState) :
    ShrincsSignIteration.Invariant depth 35 (result hash depth s) :=
  ShrincsSignOuterLoop.end_invariant hash depth 35 0 _ (by decide) (initialized s depth)

end ShrincsGolfCandidate.ShrincsSignLeafChains
#print axioms ShrincsGolfCandidate.ShrincsSignLeafChains.execute_chains
#print axioms ShrincsGolfCandidate.ShrincsSignLeafChains.final_invariant
