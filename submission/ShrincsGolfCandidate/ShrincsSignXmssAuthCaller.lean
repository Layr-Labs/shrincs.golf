import ShrincsGolfCandidate.ShrincsSignXmssAuthRoutine

/-! Saved registers survive the complete loop and are restored to the caller. -/
namespace ShrincsGolfCandidate.ShrincsSignXmssAuthCaller
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSignAuthCost (walk)
open ShrincsSignAuthCaller (walk_saved walk_untouched)
open ShrincsSignXmssAuthRoutine (walk_invariant)
open ShrincsSignAuthSaved ShrincsSignXmssAuthInvariant ShrincsSignAuthExit
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem setup_untouched (s : MachineState) (i : Fin 13) (hk : kept i = false) :
    (ShrincsSignXmssAuthSetup.setup.res.toState s).getReg (savedReg i) = s.getReg (savedReg i) := by
  fin_cases i <;> first
    | (simp [kept] at hk; done)
    | rfl

theorem setup_saved (s : MachineState) (i : Fin 13) (hk : kept i = true) :
    (ShrincsSignXmssAuthSetup.setup.res.toState s).getMem (registerSlot i) =
      s.getReg (savedReg i) := by
  have hr : readMem {} ⟨none, registerSlot i⟩ ShrincsSignXmssAuthSetup.setup.res.st.mem =
      some (.reg (savedReg i), []) := by
    fin_cases i <;> first
      | (simp [kept] at hk; done)
      | rfl
  exact Result.toState_getMem_of_read ShrincsSignXmssAuthSetup.setup.res s hr (by simp [Oblig.all])

def completed (hash : Hash) (s : MachineState) : MachineState :=
  (evalWithAnswerFn hash (walk 9 (ShrincsSignXmssAuthSetup.setup.res.toState s))).state

theorem completed_invariant (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) : Invariant base 9 (completed hash s) :=
  walk_invariant hash 9 base 0 _ (by decide) (setup_invariant base s hptr)

theorem caller_registers (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (i : Fin 13) :
    (epilogue.res.toState (completed hash s)).getReg (savedReg i) = s.getReg (savedReg i) := by
  by_cases hk : kept i = true
  · rw [restored_register _ (completed_invariant hash s base hptr).stack i hk]
    change (evalWithAnswerFn hash (walk 9 (ShrincsSignXmssAuthSetup.setup.res.toState s))).state.getMem
      (slot ⟨i.val+5, by omega⟩) = _
    rw [walk_saved]
    exact setup_saved s i hk
  · have hk' : kept i = false := by simpa using hk
    rw [untouched_register _ i hk']
    change (evalWithAnswerFn hash (walk 9 (ShrincsSignXmssAuthSetup.setup.res.toState s))).state.getReg
      (savedReg i) = _
    rw [walk_untouched hash 9 _ i hk', setup_untouched s i hk']

theorem caller_pc (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) :
    (epilogue.res.toState (completed hash s)).pc = s.getReg .x1 &&& (-2#64) := by
  rw [returned_pc _ (completed_invariant hash s base hptr).stack]
  have h := (walk_saved hash 9 (ShrincsSignXmssAuthSetup.setup.res.toState s) ⟨17, by decide⟩).trans
    (setup_saved s ⟨12, by decide⟩ rfl)
  change (completed hash s).getMem 16776120#64 = s.getReg .x1 at h
  rw [h]

end ShrincsGolfCandidate.ShrincsSignXmssAuthCaller
#print axioms ShrincsGolfCandidate.ShrincsSignXmssAuthCaller.caller_registers
#print axioms ShrincsGolfCandidate.ShrincsSignXmssAuthCaller.caller_pc
