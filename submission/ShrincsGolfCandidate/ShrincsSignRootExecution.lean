import ShrincsGolfCandidate.ShrincsSignTreeExecution

/-! Signing entry through completion of its top XMSS tree. -/
namespace ShrincsGolfCandidate.ShrincsSignRootExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignTreeCaller.run hash 9 0 (ShrincsSignEntry.setup.res.toState s)

theorem return_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 4192 := by
  rw [result, (ShrincsSignTreeCaller.restores hash 9 0 (by decide) _).pc]
  rw [(ShrincsSignEntry.setup_arguments s).2.2.2.2.2]
  decide

theorem return_stack (hash : Hash) (s : MachineState) :
    (result hash s).getReg .x2 = 16776128 :=
  (ShrincsSignTreeCaller.restores hash 9 0 (by decide) _).sp

theorem saved_return (hash : Hash) (s : MachineState) :
    (result hash s).getMem 16777208#64 = 4104 := by
  rw [result, (ShrincsSignTreeCaller.restores hash 9 0 (by decide) _).memory _ (by decide)]
  exact ShrincsSignEntry.saved_return s

theorem execute_root (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236617684)
      (ShrincsSignEntry.setup.res.toState s)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s))).charge
        324035241 292351 := by
  have h := ShrincsSignTreeExecution.execute_tree hash 9 0 (by decide)
    (ShrincsSignEntry.setup.res.toState s) rfl rfl rfl fuel
  rw [ShrincsSignTreeExecution.root_costs.1, ShrincsSignTreeExecution.root_costs.2.1,
    ShrincsSignTreeExecution.root_costs.2.2] at h
  exact h

private theorem compose (hash : Hash) (s0 s1 s2 : MachineState) (k n c b : Nat)
    (hs : Steps ShrincsMachine.signImage s0 k k s1)
    (ht : ∀ fuel, evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+n) s1) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s2)).charge c b) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage ((fuel+n)+k) s0) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s2)).charge (k+c) b := by
  rw [hs.execute, evalWithAnswerFn_map, ht, charge_charge, Nat.zero_add]

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236617706)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s))).charge
        324035263 292351 := by
  have h := compose hash _ _ _ 22 236617684 324035241 292351
    (ShrincsSignEntry.setup_steps s) (execute_root hash s) fuel
  rw [show (fuel+236617684)+22 = fuel+236617706 by omega] at h
  exact h

end ShrincsGolfCandidate.ShrincsSignRootExecution
#print axioms ShrincsGolfCandidate.ShrincsSignRootExecution.execute_entry
#print axioms ShrincsGolfCandidate.ShrincsSignRootExecution.return_pc
