import ShrincsGolfCandidate.ShrincsSignMessageHashExecution

/-! Decode the signing digest and enter the first FORS authentication-tree call. -/
namespace ShrincsGolfCandidate.ShrincsSignForsEntry
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776128) }
shrincs_block prepare := pathRun {} ShrincsMachine.signImage 5848 4000 4500 entry

theorem prepare_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 4500) 1577 1610 (prepare.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 5848 s _ _ _ _ prepare
    (by simp [prepare.res, Oblig.holds])).1

private theorem entry_eq (s : MachineState) (hp : s.pc = 4500)
    (hsp : s.getReg .x2 = 16776128) : entry.toState s 4500 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

def result (hash : Hash) (s : MachineState) : MachineState :=
  prepare.res.toState (ShrincsSignMessageHashExecution.result hash s)

theorem decode_steps (hash : Hash) (s : MachineState) :
    Steps ShrincsMachine.signImage (ShrincsSignMessageHashExecution.result hash s)
      1577 1610 (result hash s) := by
  have h := prepare_steps (ShrincsSignMessageHashExecution.result hash s)
  rw [entry_eq _ (ShrincsSignMessageHashExecution.result_pc hash s)
    (ShrincsSignMessageHashExecution.result_stack hash s)] at h
  exact h

private theorem compose (hash : Hash) (s0 s1 s2 : MachineState) (n k c d b : Nat)
    (h1 : ∀ fuel, evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+n) s0) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s1)).charge c b)
    (h2 : Steps ShrincsMachine.signImage s1 k d s2) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage ((fuel+k)+n) s0) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s2)).charge (c+d) b := by
  rw [h1, h2.execute, evalWithAnswerFn_map, charge_charge, Nat.add_zero]

theorem execute_entry (hash : Hash) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236090923)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s))).charge
        323509711 292355 := by
  have h := compose hash _ _ _ 236089346 1577 323508101 1610 292355
    (ShrincsSignMessageHashExecution.execute_entry hash s) (decode_steps hash s) fuel
  rw [show (fuel+1577)+236089346 = fuel+236090923 by omega] at h
  exact h

theorem arguments (s : MachineState) :
    (prepare.res.toState s).pc = 5848 ∧
    (prepare.res.toState s).getReg .x2 = 16776128 ∧
    (prepare.res.toState s).getReg .x1 = 4772 ∧
    (prepare.res.toState s).getReg .x12 = 0 := ⟨rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsEntry
#print axioms ShrincsGolfCandidate.ShrincsSignForsEntry.execute_entry
