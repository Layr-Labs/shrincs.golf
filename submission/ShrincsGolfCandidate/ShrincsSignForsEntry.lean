import ShrincsGolfCandidate.ShrincsSignMessageHashExecution

/-! Decode the signing digest and enter the first FORS authentication-tree call. -/
namespace ShrincsGolfCandidate.ShrincsSignForsEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def entry : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c 16776128) }
shrincs_block prepare := pathRun {} ShrincsMachine.signImage 7268 4000 5164 entry

theorem prepare_steps (s : MachineState) :
    Steps ShrincsMachine.signImage (entry.toState s 5164) 1740 1773 (prepare.res.toState s) :=
  (pathRun_sound {} ShrincsMachine.signImage 7268 s _ _ _ _ prepare
    (by simp [prepare.res, Oblig.holds])).1

private theorem entry_eq (s : MachineState) (hp : s.pc = 5164)
    (hsp : s.getReg .x2 = 16776128) : entry.toState s 5164 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

def result (hash : Hash) (s : MachineState) : MachineState :=
  prepare.res.toState (ShrincsSignMessageHashExecution.result hash s)

theorem decode_steps (hash : Hash) (s : MachineState) :
    Steps ShrincsMachine.signImage (ShrincsSignMessageHashExecution.result hash s)
      1740 1773 (result hash s) := by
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
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+236621626)
      (ShrincsSignEntry.entry.toState s 4096)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash s))).charge
        324040414 292355 := by
  have h := compose hash _ _ _ 236619886 1740 324038641 1773 292355
    (ShrincsSignMessageHashExecution.execute_entry hash s) (decode_steps hash s) fuel
  rw [show (fuel+1740)+236619886 = fuel+236621626 by omega] at h
  exact h

theorem arguments (s : MachineState) :
    (prepare.res.toState s).pc = 7268 ∧
    (prepare.res.toState s).getReg .x2 = 16776128 ∧
    (prepare.res.toState s).getReg .x1 = 5468 ∧
    (prepare.res.toState s).getReg .x12 = 0 := ⟨rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.ShrincsSignForsEntry
#print axioms ShrincsGolfCandidate.ShrincsSignForsEntry.execute_entry
