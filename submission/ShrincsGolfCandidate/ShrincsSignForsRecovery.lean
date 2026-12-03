import ShrincsGolfCandidate.ShrincsSignForsGeneration
import ShrincsGolfCandidate.ShrincsSignForsRecoveryLoop
import ShrincsGolfCandidate.ShrincsSignForsRootCompression

/-! Signing through FORS recovery and the first hypertree sibling call. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecovery
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSignForsRecoveryIteration (Invariant)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776128) }

shrincs_block prepare := pathRun {} ShrincsMachine.signImage 4992 10 4960 entry

theorem prepare_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 4960) 8 8 (prepare.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 4992 s _ _ _ _ prepare
    (by simp [prepare.res, Oblig.holds])).1

theorem initialized (s : MachineState) : Invariant 0 (prepare.res.toState s) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def recovery (hash : Hash) (s : MachineState) : ShrincsSignAuthCost.Trace :=
  ShrincsSignForsRecoveryLoop.run hash 8 0 (prepare.res.toState s)

private theorem entry_eq (s : MachineState) (hp : s.pc = 4960)
    (hsp : s.getReg .x2 = 16776128) : entry.toState s 4960 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem execute_recovery (hash : Hash) (s : MachineState) (hp : s.pc = 4960)
    (hsp : s.getReg .x2 = 16776128) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+147336) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+147328-(recovery hash s).steps) (recovery hash s).state)).charge
        ((recovery hash s).cycles+8) 136 := by
  have hs := (prepare_steps s).execute (fuel+147328)
  rw [entry_eq s hp hsp] at hs
  rw [show fuel+147336 = (fuel+147328)+8 by omega, hs, evalWithAnswerFn_map,
    ShrincsSignForsRecoveryLoop.execute_ten hash _ (initialized s) (by rfl) fuel,
    charge_charge]
  rw [Nat.add_comm 8]
  rfl

private theorem loop_exit_pc (hash : Hash) (n i : Nat) (s : MachineState)
    (hn : 0 < n) (h : i+n = 8) :
    (ShrincsSignForsRecoveryLoop.run hash n i s).state.pc = 5116 := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    have hi : i < 8 := by omega
    rw [ShrincsSignForsRecoveryLoop.run_succ hash n i s hi]
    cases n with
    | zero =>
      simp only [ShrincsSignForsRecoveryLoop.run]
      rw [ShrincsSignForsRecoveryIteration.next_pc, if_pos (by dsimp; omega)]
    | succ n => exact ih (i+1) _ (by omega) (by omega)

theorem recovery_pc (hash : Hash) (s : MachineState) : (recovery hash s).state.pc = 5116 :=
  loop_exit_pc hash 8 0 _ (by decide) (by decide)

theorem recovery_stack (hash : Hash) (s : MachineState) :
    (recovery hash s).state.getReg .x2 = 16776128 :=
  (ShrincsSignForsRecoveryLoop.invariant hash 8 0 _ (by decide) (initialized s)).stack

def afterGeneration (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignForsGeneration.result hash s

def rootsAnswer (hash : Hash) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput (ShrincsSignForsRootCompression.frame.res.toState (recovery hash s).state)))

def completed (hash : Hash) (s : MachineState) : MachineState :=
  ShrincsSignForsRootCompression.returned (recovery hash s).state (rootsAnswer hash s)

def result (hash : Hash) (s : MachineState) : MachineState :=
  completed hash (afterGeneration hash s)

private theorem compression_entry_eq (s : MachineState) (hp : s.pc = 5116)
    (hsp : s.getReg .x2 = 16776128) : ShrincsSignForsRootCompression.entry.toState s 5116 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem execute_completed (hash : Hash) (s : MachineState) (hp : s.pc = 4960)
    (hsp : s.getReg .x2 = 16776128) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+149666) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+147328-(recovery hash s).steps) (completed hash s))).charge
        ((recovery hash s).cycles+3237) 139 := by
  have ht := (ShrincsSignForsRecoveryLoop.ten_bounds hash (prepare.res.toState s)).1
  change (recovery hash s).steps ≤ 147328 at ht
  have hc := ShrincsSignForsRootCompression.execute_compression (recovery hash s).state
    (fuel+147328-(recovery hash s).steps)
  rw [compression_entry_eq _ (recovery_pc hash s) (recovery_stack hash s)] at hc
  rw [show fuel+149666 = (fuel+2330)+147336 by omega,
    execute_recovery hash s hp hsp (fuel+2330)]
  rw [show fuel+2330+147328-(recovery hash s).steps =
      (fuel+147328-(recovery hash s).steps)+2330 by omega, hc,
    evalWithAnswerFn_bind, evalWithAnswerFn_map, charge_charge]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage
    (fuel+147328-(recovery hash s).steps) (completed hash s))).charge
    ((recovery hash s).cycles+8+3229) (136+3) = _
  rw [show (recovery hash s).cycles+8+3229 = (recovery hash s).cycles+3237 by omega]

private theorem combine_charge (r : Execution) (c : Nat) :
    (r.charge (c+3237) 139).charge 2180876670 1865075 =
      r.charge (c+2180879907) 1865214 := by
  rw [charge_charge]
  rw [show 2180876670+(c+3237) = c+2180879907 by omega]

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1623364253)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+147328-(recovery hash (afterGeneration hash s)).steps) (result hash s))).charge
        ((recovery hash (afterGeneration hash s)).cycles+2180879907) 1865214 := by
  have hg := ShrincsSignForsGeneration.execute_entry hash s (fuel+149666)
  rw [show fuel+149666+1623214587 = fuel+1623364253 by omega] at hg
  have hr := execute_completed hash (afterGeneration hash s)
    (ShrincsSignForsGeneration.result_pc hash s) (ShrincsSignForsGeneration.result_stack hash s) fuel
  exact hg.trans ((congrArg (fun r : Execution => r.charge 2180876670 1865075) hr).trans
    (combine_charge _ _))

theorem result_pc (hash : Hash) (s : MachineState) : (result hash s).pc = 6648 :=
  ShrincsSignForsRootCompression.returned_pc _ _

theorem result_stack (hash : Hash) (s : MachineState) : (result hash s).getReg .x2 = 16776128 :=
  ShrincsSignForsRootCompression.returned_stack _ _

end ShrincsGolfCandidate.ShrincsSignForsRecovery
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecovery.execute_entry
