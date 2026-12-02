import ShrincsGolfCandidate.ShrincsSignAuthExit

/-! Saved registers survive the complete loop and are restored to the caller. -/
namespace ShrincsGolfCandidate.ShrincsSignAuthCaller
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSignAuthIteration ShrincsSignAuthSelect ShrincsSignAuthCost
  ShrincsSignAuthSaved ShrincsSignAuthInvariant ShrincsSignAuthExit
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
        (ShrincsSignAuthHashFrame.pairQuery (selected s)))
      exact (ih (afterIteration s answer)).trans (iteration_saved s answer i)

theorem walk_untouched (hash : Hash) (n : Nat) (s : MachineState) (r : Reg)
    (hr : ShrincsSignAuthIteration.untouchedReg r) :
    (evalWithAnswerFn hash (walk n s)).state.getReg r = s.getReg r := by
  induction n generalizing s with
  | zero => simp [walk, evalWithAnswerFn_pure]
  | succ n ih =>
      simp only [walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      let answer := evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
        (ShrincsSignAuthHashFrame.pairQuery (ShrincsSignAuthSelect.selected s)))
      exact (ih (ShrincsSignAuthIteration.afterIteration s answer)).trans
        (ShrincsSignAuthIteration.iteration_untouched s answer r hr)

theorem setup_saved (s : MachineState) (i : Fin 13) (hi : kept i = true) :
    (ShrincsSignAuthSetup.setup.res.toState s).getMem (registerSlot i) =
      s.getReg (savedReg i) := by
  have hr : readMem {} ⟨none, registerSlot i⟩ ShrincsSignAuthSetup.setup.res.st.mem =
      some (.reg (savedReg i), []) := by
    fin_cases i <;> first | exact absurd hi (by decide) | rfl
  exact Result.toState_getMem_of_read ShrincsSignAuthSetup.setup.res s hr (by simp [Oblig.all])

theorem setup_untouched (s : MachineState) (r : Reg) (hr : ShrincsSignAuthIteration.untouchedReg r) :
    (ShrincsSignAuthSetup.setup.res.toState s).getReg r = s.getReg r := by
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def completed (hash : Hash) (s : MachineState) : MachineState :=
  (evalWithAnswerFn hash (walk 13 (ShrincsSignAuthSetup.setup.res.toState s))).state

theorem completed_invariant (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) : Invariant base 13 (completed hash s) :=
  walk_invariant hash 13 base 0 _ (by decide) (setup_invariant base s hptr)

theorem caller_registers (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) (i : Fin 13) :
    (epilogue.res.toState (completed hash s)).getReg (savedReg i) = s.getReg (savedReg i) := by
  cases hk : kept i
  · rw [untouched_register _ i hk]
    have hr := untouched_of_kept i hk
    unfold completed
    rw [walk_untouched hash 13 _ _ hr]
    exact setup_untouched s _ hr
  · rw [restored_register _ (completed_invariant hash s base hptr).stack i hk]
    change (evalWithAnswerFn hash (walk 13 (ShrincsSignAuthSetup.setup.res.toState s))).state.getMem
      (slot ⟨i.val+5, by omega⟩) = _
    rw [walk_saved]
    exact setup_saved s i hk

theorem caller_pc (hash : Hash) (s : MachineState) (base : Nat)
    (hptr : s.getReg .x12 = BitVec.ofNat 64 base) :
    (epilogue.res.toState (completed hash s)).pc = s.getReg .x1 &&& (-2#64) := by
  rw [returned_pc _ (completed_invariant hash s base hptr).stack]
  have h := (walk_saved hash 13 (ShrincsSignAuthSetup.setup.res.toState s) ⟨17, by decide⟩).trans
    (setup_saved s ⟨12, by decide⟩ rfl)
  change (completed hash s).getMem 16776120#64 = s.getReg .x1 at h
  rw [h]

end ShrincsGolfCandidate.ShrincsSignAuthCaller
#print axioms ShrincsGolfCandidate.ShrincsSignAuthCaller.caller_registers
#print axioms ShrincsGolfCandidate.ShrincsSignAuthCaller.caller_pc
