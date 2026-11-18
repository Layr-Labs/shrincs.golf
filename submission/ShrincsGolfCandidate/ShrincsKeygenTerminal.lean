import ShrincsGolfCandidate.ShrincsKeygenExit

/-! Complete key-generation execution for every loaded secret key and hash oracle. -/
namespace ShrincsGolfCandidate.ShrincsKeygenTerminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def tree (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsKeygenTreeCaller.run hash 9 (ShrincsKeygenEntry.setup.res.toState s)

theorem tree_pc (hash : Hash) (s : MachineState) : (tree hash s).pc = 4136 := by
  rw [tree, (ShrincsKeygenTreeCaller.restores hash 9 (by decide) _).pc]
  rw [(ShrincsKeygenEntry.setup_arguments s).2.2.2]
  decide

theorem tree_stack (hash : Hash) (s : MachineState) : (tree hash s).getReg .x2 = 16777200 :=
  (ShrincsKeygenTreeCaller.restores hash 9 (by decide) _).sp

theorem tree_return (hash : Hash) (s : MachineState) : (tree hash s).getMem 16777208#64 = 4104 := by
  rw [tree, (ShrincsKeygenTreeCaller.restores hash 9 (by decide) _).memory _ (by decide)]
  rfl

def result (hash : Hash) (s : MachineState) : Execution :=
  { exit := .success, state := ShrincsKeygenExit.terminalState (tree hash s)
    cycles := 324030684, compressions := 292351 }

private theorem finish_charge (s : MachineState) :
    (({ exit := .success, state := s, cycles := 36, compressions := 0 } : Execution).charge
      324030640 292351).charge 8 0 =
      { exit := .success, state := s, cycles := 324030684, compressions := 292351 } := by
  simp [Execution.charge]

theorem execute_root (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+236613083)
      (ShrincsKeygenEntry.setup.res.toState s)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (tree hash s))).charge
        324030640 292351 := by
  have h := ShrincsKeygenTreeExecution.execute_tree hash 9 (by decide)
    (ShrincsKeygenEntry.setup.res.toState s) rfl rfl rfl fuel
  rw [ShrincsKeygenTreeExecution.root_costs.1, ShrincsKeygenTreeExecution.root_costs.2.1,
    ShrincsKeygenTreeExecution.root_costs.2.2] at h
  exact h

private theorem compose (hash : Hash) (s0 s1 s2 s3 : MachineState)
    (k n m c b : Nat)
    (hs : Steps ShrincsMachine.keygenImage s0 k k s1)
    (ht : ∀ fuel, evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+n) s1) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel s2)).charge c b)
    (he : ∀ fuel, execute ShrincsMachine.keygenImage (fuel+m) s2 =
      pure { exit := .success, state := s3, cycles := m, compressions := 0 }) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage ((fuel+m+n)+k) s0) =
      (({ exit := .success, state := s3, cycles := m, compressions := 0 } : Execution).charge c b).charge k 0 := by
  rw [hs.execute, evalWithAnswerFn_map, ht, he, evalWithAnswerFn_pure]

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+236613127)
      (ShrincsKeygenEntry.entry.toState s 4096)) = result hash s := by
  have h := compose hash _ _ _ _ 8 236613083 36 324030640 292351
    (ShrincsKeygenEntry.setup_steps s) (execute_root hash s)
    (ShrincsKeygenExit.execute_exit (tree hash s) (tree_pc hash s) (tree_stack hash s)
      (tree_return hash s)) fuel
  rw [show (fuel+36+236613083)+8 = fuel+236613127 by omega, finish_charge] at h
  exact h

private theorem entry_eq (s : MachineState) (hp : s.pc = 4096) (hsp : s.getReg .x2 = 16777216) :
    ShrincsKeygenEntry.entry.toState s 4096 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem execute_loaded (hash : Hash) (sk : SecretKey) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+236613127)
      (initialState ShrincsMachine.submission .keygen sk)) =
      result hash (initialState ShrincsMachine.submission .keygen sk) := by
  have h := execute_entry hash (initialState ShrincsMachine.submission .keygen sk) fuel
  have hp : (initialState ShrincsMachine.submission .keygen sk).pc = 4096 := by
    simp [initialState, inputBuffers, MachineState.pc_writeBytesAsWords, initialMachine]
  rw [entry_eq _ hp rfl] at h
  exact h

end ShrincsGolfCandidate.ShrincsKeygenTerminal
#print axioms ShrincsGolfCandidate.ShrincsKeygenTerminal.execute_loaded
