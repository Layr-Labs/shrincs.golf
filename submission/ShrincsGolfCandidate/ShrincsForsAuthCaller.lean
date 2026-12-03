import ShrincsGolfCandidate.ShrincsForsAuthExit

/-! Saved registers survive the complete loop and are restored to the caller. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthCaller
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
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

theorem iteration_untouched (s : MachineState) (a : BitVec 256) (i : Fin 13)
    (hk : kept i = false) :
    (afterIteration s a).getReg (savedReg i) = s.getReg (savedReg i) := by
  fin_cases i <;> first
    | (simp [kept] at hk; done)
    | (unfold afterIteration ShrincsForsAuthHashReturn.returned ShrincsForsAuthHashReturn.afterHash
       by_cases hb : s.getReg .x14 &&& 1 = 0
       · rw [selected, if_pos hb]; rfl
       · rw [selected, if_neg hb]; rfl)

theorem walk_untouched (hash : Hash) (n : Nat) (s : MachineState) (i : Fin 13)
    (hk : kept i = false) :
    (evalWithAnswerFn hash (walk n s)).state.getReg (savedReg i) = s.getReg (savedReg i) := by
  induction n generalizing s with
  | zero => simp [walk, evalWithAnswerFn_pure]
  | succ n ih =>
      simp only [walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      let answer := evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
        (ShrincsForsAuthHashFrame.pairQuery (selected s)))
      exact (ih (afterIteration s answer)).trans (iteration_untouched s answer i hk)

theorem setup_untouched (s : MachineState) (i : Fin 13) (hk : kept i = false) :
    (ShrincsForsAuthSetup.setup.res.toState s).getReg (savedReg i) = s.getReg (savedReg i) := by
  fin_cases i <;> first
    | (simp [kept] at hk; done)
    | rfl

theorem setup_saved (s : MachineState) (i : Fin 13) (hk : kept i = true) :
    (ShrincsForsAuthSetup.setup.res.toState s).getMem (registerSlot i) =
      s.getReg (savedReg i) := by
  have hr : readMem {} ⟨none, registerSlot i⟩ ShrincsForsAuthSetup.setup.res.st.mem =
      some (.reg (savedReg i), []) := by
    fin_cases i <;> first
      | (simp [kept] at hk; done)
      | rfl
  exact Result.toState_getMem_of_read ShrincsForsAuthSetup.setup.res s hr (by simp [Oblig.all])

def completed (hash : Hash) (s : MachineState) : MachineState :=
  (evalWithAnswerFn hash (walk 16 (ShrincsForsAuthSetup.setup.res.toState s))).state

theorem completed_invariant (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) : Invariant base 16 (completed hash s) :=
  walk_invariant hash 16 base 0 _ (by decide) (setup_invariant base s hptr)

theorem caller_registers (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (i : Fin 13) :
    (epilogue.res.toState (completed hash s)).getReg (savedReg i) = s.getReg (savedReg i) := by
  by_cases hk : kept i = true
  · rw [restored_register _ (completed_invariant hash s base hptr).stack i hk]
    change (evalWithAnswerFn hash (walk 16 (ShrincsForsAuthSetup.setup.res.toState s))).state.getMem
      (slot ⟨i.val+5, by omega⟩) = _
    rw [walk_saved]
    exact setup_saved s i hk
  · have hk' : kept i = false := by simpa using hk
    rw [untouched_register _ i hk']
    change (evalWithAnswerFn hash (walk 16 (ShrincsForsAuthSetup.setup.res.toState s))).state.getReg
      (savedReg i) = _
    rw [walk_untouched hash 16 _ i hk', setup_untouched s i hk']

theorem caller_pc (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (hret : s.getReg .x1 = 4604) :
    (epilogue.res.toState (completed hash s)).pc = 4604 := by
  apply returned_pc _ (completed_invariant hash s base hptr).stack
  exact (walk_saved hash 16 (ShrincsForsAuthSetup.setup.res.toState s) ⟨17, by decide⟩).trans
    ((setup_saved s ⟨12, by decide⟩ rfl).trans hret)

end ShrincsGolfCandidate.ShrincsForsAuthCaller
#print axioms ShrincsGolfCandidate.ShrincsForsAuthCaller.caller_registers
#print axioms ShrincsGolfCandidate.ShrincsForsAuthCaller.caller_pc
