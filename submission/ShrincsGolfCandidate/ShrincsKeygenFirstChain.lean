import ShrincsGolfCandidate.ShrincsKeygenChainLoop

/-! The first complete WOTS chain from key-generation leaf entry. -/
namespace ShrincsGolfCandidate.ShrincsKeygenFirstChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def entry : SymState := { SymState.init with regs := RegFile.init.set .x2 (.c 16770000) }
shrincs_block setup := pathRun {} ShrincsMachine.keygenImage 4740 5 4728 entry

theorem setup_steps (s : MachineState) :
    Steps ShrincsMachine.keygenImage (entry.toState s 4728) 3 3 (setup.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.keygenImage 4740 s _ _ _ _ setup
    (by simp [setup.res, Oblig.holds])).1

private theorem entry_eq (s : MachineState) (hp : s.pc = 4728) (hsp : s.getReg .x2 = 16770000) :
    entry.toState s 4728 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

def secretAnswer (hash : Hash) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput (ShrincsKeygenLeafHash.frame.res.toState (ShrincsKeygenLeafHash.callSecret.res.toState s))))

def secretResult (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsKeygenLeafHash.returned (ShrincsKeygenLeafHash.callSecret.res.toState s) (secretAnswer hash s)

def chainStart (hash : Hash) (s : MachineState) : MachineState :=
  setup.res.toState (secretResult hash s)

def result (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsKeygenChainLoop.run hash 15 0 (chainStart hash s)

theorem initialized (hash : Hash) (s : MachineState) :
    ShrincsKeygenChainLoop.Invariant 0 (chainStart hash s) := ⟨rfl, rfl, rfl⟩

theorem execute_first_chain (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12929)
      ((ShrincsKeygenEntry.nodeEntry ⟨0, by decide⟩).toState s 4272)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage fuel (result hash s))).charge 17713 16 := by
  rw [show fuel+12929 = (fuel+12108)+821 by omega,
    ShrincsKeygenLeafHash.execute_first_secret s (fuel+12108)]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12108)
    (secretResult hash s))).charge 1120 1 = _
  have h := (setup_steps (secretResult hash s)).execute (fuel+12105)
  rw [entry_eq _ rfl rfl] at h
  rw [show fuel+12108 = (fuel+12105)+3 by omega, h, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash (execute ShrincsMachine.keygenImage (fuel+12105)
    (chainStart hash s))).charge 3 0).charge 1120 1 = _
  rw [ShrincsKeygenChainLoop.execute_fifteen hash _ (initialized hash s) rfl fuel,
    charge_charge, charge_charge]
  rfl

theorem exit_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 4804 :=
  ShrincsKeygenChainLoop.exit_pc hash 15 0 _ (by decide) (by decide)

end ShrincsGolfCandidate.ShrincsKeygenFirstChain
#print axioms ShrincsGolfCandidate.ShrincsKeygenFirstChain.execute_first_chain
