import ShrincsGolfCandidate.ShrincsForsAuthExit

/-! Saved registers survive the complete loop and are restored to the caller. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsForsAuthIteration ShrincsForsAuthSelect ShrincsForsAuthCost
  ShrincsForsAuthSaved ShrincsForsAuthInvariant ShrincsForsAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem walk_saved (hash : Hash) (n : Nat) (s : MachineState) (i : Fin 18) :
    (evalWithAnswerFn hash (walk n s)).state.getMem (slot i) = s.getMem (slot i) := by
  induction n generalizing s with
  | zero => simp [walk, evalWithAnswerFn_pure]
  | succ n ih =>
      simp only [walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      let answer := evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
        (ShrincsForsAuthHashFrame.pairQuery (selected s)))
      exact (ih (afterIteration s answer)).trans (iteration_saved s answer i)

theorem setup_saved (s : MachineState) (i : Fin 13) :
    (ShrincsForsAuthSetup.setup.res.toState s).getMem (registerSlot i) =
      s.getReg (savedReg i) := by
  have hr : readMem {} ⟨none, registerSlot i⟩ ShrincsForsAuthSetup.setup.res.st.mem =
      some (.reg (savedReg i), []) := by fin_cases i <;> rfl
  exact Result.toState_getMem_of_read ShrincsForsAuthSetup.setup.res s hr (by simp [Oblig.all])

def completed (hash : Hash) (s : MachineState) : MachineState :=
  (evalWithAnswerFn hash (walk 13 (ShrincsForsAuthSetup.setup.res.toState s))).state

theorem completed_invariant (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) : Invariant base 13 (completed hash s) :=
  walk_invariant hash 13 base 0 _ (by decide) (setup_invariant base s hptr)

theorem caller_registers (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (i : Fin 13) :
    (epilogue.res.toState (completed hash s)).getReg (savedReg i) = s.getReg (savedReg i) := by
  rw [restored_register _ (completed_invariant hash s base hptr).stack]
  change (evalWithAnswerFn hash (walk 13 (ShrincsForsAuthSetup.setup.res.toState s))).state.getMem
    (slot ⟨i.val+5, by omega⟩) = _
  rw [walk_saved]
  exact setup_saved s i

theorem caller_pc (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (hret : s.getReg .x1 = 5012) :
    (epilogue.res.toState (completed hash s)).pc = 5012 := by
  apply returned_pc _ (completed_invariant hash s base hptr).stack
  exact (walk_saved hash 13 (ShrincsForsAuthSetup.setup.res.toState s) ⟨17, by decide⟩).trans
    ((setup_saved s ⟨12, by decide⟩).trans hret)

end ShrincsGolfCandidate.ShrincsForsAuthCaller
#print axioms ShrincsGolfCandidate.ShrincsForsAuthCaller.caller_registers
#print axioms ShrincsGolfCandidate.ShrincsForsAuthCaller.caller_pc
