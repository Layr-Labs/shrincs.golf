import ShrincsGolfCandidate.ShrincsXmssReturnAddress
import ShrincsGolfCandidate.ShrincsVerifyExit

/-! The five-layer computation, final root comparison, and verifier halt. -/
namespace ShrincsGolfCandidate.ShrincsHypertreeTerminal
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsLayerInvariant
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem advance_saved (s : MachineState) (i : Fin 5) :
    ((ShrincsLayerAdvance.result i).toState s).getMem 16777208#64 = s.getMem 16777208#64 := by
  fin_cases i <;> rfl

theorem iteration_saved (hash : Hash) (s : MachineState) (i : Fin 5) :
    (ShrincsLayerIteration.trace hash s i).state.getMem 16777208#64 = s.getMem 16777208#64 :=
  (advance_saved _ i).trans (ShrincsXmssReturnAddress.layer_return hash s i)

theorem run_saved (hash : Hash) (n i : Nat) (s : MachineState) :
    (ShrincsHypertreeLoop.run hash n i s).state.getMem 16777208#64 = s.getMem 16777208#64 := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    by_cases hi : i < 5
    · simp only [ShrincsHypertreeLoop.run, dif_pos hi]
      exact (ih (i+1) _).trans (iteration_saved hash s ⟨i, hi⟩)
    · simp only [ShrincsHypertreeLoop.run, dif_neg hi]

theorem run_invariant (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : Invariant i s) (h : i+n ≤ 5) :
    Invariant (i+n) (ShrincsHypertreeLoop.run hash n i s).state := by
  induction n generalizing i s with
  | zero => simpa [ShrincsHypertreeLoop.run] using hs
  | succ n ih =>
    have hi : i < 5 := by omega
    have hr := ih (i+1) (ShrincsLayerIteration.trace hash s ⟨i, hi⟩).state
      (next_invariant hash s ⟨i, hi⟩) (by omega)
    simp only [ShrincsHypertreeLoop.run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem saved_return (hash : Hash) (s : MachineState) :
    (ShrincsHypertreeEntry.trace hash s).state.getMem 16777208#64 = s.getMem 16777208#64 := by
  rw [ShrincsHypertreeEntry.trace, run_saved]
  rfl

theorem exit_stack (hash : Hash) (s : MachineState) :
    (ShrincsHypertreeEntry.trace hash s).state.getReg .x2 = 16776288 :=
  (run_invariant hash 5 0 _ (ShrincsHypertreeEntry.initialized s) (by decide)).stack

def result (hash : Hash) (s : MachineState) : Execution :=
  let t := ShrincsHypertreeEntry.trace hash s
  { exit := if t.state.getReg .x10 = t.state.getMem 160 ∧ t.state.getReg .x11 = t.state.getMem 168
      then .success else .failure
    state := ShrincsVerifyExit.terminalState t.state
    cycles := t.cycles+33
    compressions := t.blocks }

private theorem setPC_self (s : MachineState) (h : s.pc = 5164) : s.setPC 5164 = s := by
  apply MachineState.ext' <;> try rfl
  exact h.symm

private theorem finish_charge (e : Exit) (s : MachineState) (c b : Nat) :
    ({ exit := e, state := s, cycles := 23, compressions := 0 } : Execution).charge (10+c) b =
    { exit := e, state := s, cycles := c+33, compressions := b } := by
  unfold Execution.charge
  rw [show 10+c+23 = c+33 by omega, Nat.add_zero]
  rfl

theorem execute_terminal (hash : Hash) (s : MachineState) (hp : s.pc = 4784)
    (hsp : s.getReg .x2 = 16776288) (hret : s.getMem 16777208#64 = 4104) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+2211283) s) = result hash s := by
  rw [show fuel+2211283 = (fuel+23)+2211260 by omega,
    ShrincsHypertreeEntry.execute_hypertree hash s hp hsp (fuel+23)]
  have ht := ShrincsHypertreeEntry.bounds hash s
  let t := ShrincsHypertreeEntry.trace hash s
  have hb : t.steps ≤ 2211250 := by have hh := ht.1; dsimp only [t]; omega
  have he := ShrincsVerifyExit.execute_exit t.state (fuel+2211250-t.steps)
    (exit_stack hash s) ((saved_return hash s).trans hret)
  have hp' : t.state.setPC 5164 = t.state :=
    setPC_self t.state (ShrincsHypertreeEntry.exit_pc hash s)
  rw [hp'] at he
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
    (fuel+23+2211250-t.steps) t.state)).charge (10+t.cycles) t.blocks = _
  rw [show fuel+23+2211250-t.steps = (fuel+2211250-t.steps)+23 by omega, he, evalWithAnswerFn_pure]
  unfold result
  exact finish_charge _ _ t.cycles t.blocks

theorem result_bounds (hash : Hash) (s : MachineState) :
    (result hash s).cycles ≤ 3029565 ∧ (result hash s).compressions ≤ 2720 := by
  have h := ShrincsHypertreeEntry.bounds hash s
  change (ShrincsHypertreeEntry.trace hash s).cycles+33 ≤ 3029565 ∧
    (ShrincsHypertreeEntry.trace hash s).blocks ≤ 2720
  exact ⟨by omega, h.2.2⟩

end ShrincsGolfCandidate.ShrincsHypertreeTerminal
#print axioms ShrincsGolfCandidate.ShrincsHypertreeTerminal.execute_terminal
