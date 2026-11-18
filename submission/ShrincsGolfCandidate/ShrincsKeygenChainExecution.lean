import ShrincsGolfCandidate.ShrincsKeygenEndpoint

/-! Secret generation and all fifteen hashes for an arbitrary outer chain position. -/
namespace ShrincsGolfCandidate.ShrincsKeygenChainExecution
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def entry : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c 16770000) }
shrincs_block callSecret := pathRun {} ShrincsMachine.keygenImage 5036 20 4680 entry

theorem call_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage (entry.toState s 4680) 12 12 (callSecret.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 5036 s _ _ _ _ callSecret
    (by simp [callSecret.res, Oblig.holds])).1

private theorem entry_eq (s : MachineState) (hp : s.pc = 4680) (hsp : s.getReg .x2 = 16770000) :
    entry.toState s 4680 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem helper_entry (s : MachineState) :
    ShrincsKeygenLeafHash.helperEntry.toState (callSecret.res.toState s) 5036 = callSecret.res.toState s := by
  apply MachineState.ext' <;> try rfl
  funext r; cases r <;> rfl

def secretAnswer (hash : Hash) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput (ShrincsKeygenLeafHash.frame.res.toState (callSecret.res.toState s))))
def secretResult (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsKeygenLeafHash.returned (callSecret.res.toState s) (secretAnswer hash s)
def chainStart (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsKeygenFirstChain.setup.res.toState (secretResult hash s)
def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsKeygenChainLoop.run hash 15 0 (chainStart hash s)

theorem initialized (hash : Hash) (s : MachineState) (hl : s.getReg .x20 = 15) :
    ShrincsKeygenChainLoop.Invariant 0 (chainStart hash s) := ⟨rfl, rfl, hl⟩

private theorem setup_entry_eq (s : MachineState) (hp : s.pc = 4728) (hsp : s.getReg .x2 = 16770000) :
    ShrincsKeygenFirstChain.entry.toState s 4728 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem setup_entry (hash : Hash) (s : MachineState) :
    ShrincsKeygenFirstChain.entry.toState (secretResult hash s) 4728 = secretResult hash s :=
  setup_entry_eq _ rfl rfl

theorem execute_chain (hash : Hash) (s : MachineState) (hp : s.pc = 4680)
    (hsp : s.getReg .x2 = 16770000) (hl : s.getReg .x20 = 15) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12911) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (result hash s))).charge 17695 16 := by
  have hc := (call_steps s).execute (fuel+12899)
  rw [entry_eq s hp hsp] at hc
  have hh := ShrincsKeygenLeafHash.execute_helper (callSecret.res.toState s) (fuel+12108)
  rw [helper_entry] at hh
  rw [show fuel+12911 = (fuel+12899)+12 by omega, hc, evalWithAnswerFn_map,
    show fuel+12899 = (fuel+12108)+791 by omega, hh]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12108)
    (secretResult hash s))).charge 1090 1).charge 12 0 = _
  have h := (ShrincsKeygenFirstChain.setup_steps (secretResult hash s)).execute (fuel+12105)
  rw [setup_entry] at h
  rw [show fuel+12108 = (fuel+12105)+3 by omega, h, evalWithAnswerFn_map]
  change (((evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12105)
    (chainStart hash s))).charge 3 0).charge 1090 1).charge 12 0 = _
  rw [ShrincsKeygenChainLoop.execute_fifteen hash _ (initialized hash s hl) rfl fuel,
    charge_charge, charge_charge, charge_charge]
  rfl

theorem exit_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 4804 :=
  ShrincsKeygenChainLoop.exit_pc hash 15 0 _ (by decide) (by decide)

theorem result_stack (hash : Hash) (s : MachineState) (hl : s.getReg .x20 = 15) :
    (result hash s).getReg .x2 = 16770000 :=
  (ShrincsKeygenChainLoop.end_invariant hash 15 0 _ (by decide) (initialized hash s hl)).stack

theorem result_limit (hash : Hash) (s : MachineState) (hl : s.getReg .x20 = 15) :
    (result hash s).getReg .x20 = 15 :=
  (ShrincsKeygenChainLoop.end_invariant hash 15 0 _ (by decide) (initialized hash s hl)).limit

theorem start_preserved (hash : Hash) (s : MachineState) (r : Fin 5) :
    (chainStart hash s).getReg (ShrincsKeygenChainPreserved.reg r) =
      s.getReg (ShrincsKeygenChainPreserved.reg r) := by
  fin_cases r <;> rfl

theorem result_preserved (hash : Hash) (s : MachineState) (r : Fin 5) :
    (result hash s).getReg (ShrincsKeygenChainPreserved.reg r) =
      s.getReg (ShrincsKeygenChainPreserved.reg r) :=
  (ShrincsKeygenChainPreserved.loop_preserved hash 15 0 _ r).trans (start_preserved hash s r)

end ShrincsGolfCandidate.ShrincsKeygenChainExecution
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainExecution.execute_chain
#print axioms ShrincsGolfCandidate.ShrincsKeygenChainExecution.result_preserved
