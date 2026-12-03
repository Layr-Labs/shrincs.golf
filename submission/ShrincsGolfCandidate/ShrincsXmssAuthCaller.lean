import ShrincsGolfCandidate.ShrincsXmssAuthRoutine

/-! Saved registers survive the complete loop and are restored to the caller. -/
namespace ShrincsGolfCandidate.ShrincsXmssAuthCaller
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsForsAuthCost (walk)
open ShrincsForsAuthCaller (walk_saved walk_untouched)
open ShrincsXmssAuthRoutine (walk_invariant)
open ShrincsForsAuthSaved ShrincsXmssAuthInvariant ShrincsForsAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem setup_untouched (s : MachineState) (i : Fin 13) (hk : kept i = false) :
    (ShrincsXmssAuthSetup.setup.res.toState s).getReg (savedReg i) = s.getReg (savedReg i) := by
  fin_cases i <;> first
    | (simp [kept] at hk; done)
    | rfl

theorem setup_saved (s : MachineState) (i : Fin 13) (hk : kept i = true) :
    (ShrincsXmssAuthSetup.setup.res.toState s).getMem (registerSlot i) =
      s.getReg (savedReg i) := by
  have hr : readMem {} ⟨none, registerSlot i⟩ ShrincsXmssAuthSetup.setup.res.st.mem =
      some (.reg (savedReg i), []) := by
    fin_cases i <;> first
      | (simp [kept] at hk; done)
      | rfl
  exact Result.toState_getMem_of_read ShrincsXmssAuthSetup.setup.res s hr (by simp [Oblig.all])

def completed (hash : Hash) (s : MachineState) : MachineState :=
  (evalWithAnswerFn hash (walk 9 (ShrincsXmssAuthSetup.setup.res.toState s))).state

theorem completed_invariant (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) : Invariant base 9 (completed hash s) :=
  walk_invariant hash 9 base 0 _ (by decide) (setup_invariant base s hptr)

theorem caller_registers (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (i : Fin 13) :
    (epilogue.res.toState (completed hash s)).getReg (savedReg i) = s.getReg (savedReg i) := by
  by_cases hk : kept i = true
  · rw [restored_register _ (completed_invariant hash s base hptr).stack i hk]
    change (evalWithAnswerFn hash (walk 9 (ShrincsXmssAuthSetup.setup.res.toState s))).state.getMem
      (slot ⟨i.val+5, by omega⟩) = _
    rw [walk_saved]
    exact setup_saved s i hk
  · have hk' : kept i = false := by simpa using hk
    rw [untouched_register _ i hk']
    change (evalWithAnswerFn hash (walk 9 (ShrincsXmssAuthSetup.setup.res.toState s))).state.getReg
      (savedReg i) = _
    rw [walk_untouched hash 9 _ i hk', setup_untouched s i hk']

private theorem returned_pc9 (s : MachineState) (hsp : s.getReg .x2 = 16776000)
    (hret : s.getMem 16776280#64 = 4784) : (epilogue.res.toState s).pc = 4784 := by
  simp [Result.toState, SymState.toState, epilogue.res, RegFile.get, E.eval, BinOp.eval, hsp, hret]

theorem caller_pc (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (hret : s.getReg .x1 = 4784) :
    (epilogue.res.toState (completed hash s)).pc = 4784 := by
  apply returned_pc9 _ (completed_invariant hash s base hptr).stack
  exact (walk_saved hash 9 (ShrincsXmssAuthSetup.setup.res.toState s) ⟨17, by decide⟩).trans
    ((setup_saved s ⟨12, by decide⟩ rfl).trans hret)

end ShrincsGolfCandidate.ShrincsXmssAuthCaller
#print axioms ShrincsGolfCandidate.ShrincsXmssAuthCaller.caller_registers
#print axioms ShrincsGolfCandidate.ShrincsXmssAuthCaller.caller_pc
