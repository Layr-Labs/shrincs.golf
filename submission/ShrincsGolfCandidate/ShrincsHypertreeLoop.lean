import ShrincsGolfCandidate.ShrincsLayerIteration

/-! Continuous execution of the five-layer hypertree verifier. -/
namespace ShrincsGolfCandidate.ShrincsHypertreeLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsLayerInvariant
open ShrincsWotsOuterLoop (Trace)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def run (hash : Hash) : Nat → Nat → MachineState → Trace
  | 0, _, s => ⟨s, 0, 0, 0⟩
  | n+1, i, s =>
    if hi : i < 5 then
      let j : Fin 5 := ⟨i, hi⟩
      let t := ShrincsLayerIteration.trace hash s j
      let rest := run hash n (i+1) t.state
      ⟨rest.state, t.steps+rest.steps, t.cycles+rest.cycles, t.blocks+rest.blocks⟩
    else ⟨s, 0, 0, 0⟩

theorem bounds (hash : Hash) (n i : Nat) (s : MachineState) (h : i+n ≤ 5) :
    (run hash n i s).steps ≤ 443230*n ∧ (run hash n i s).cycles ≤ 605895*n ∧
    (run hash n i s).blocks ≤ 544*n := by
  induction n generalizing i s with
  | zero => simp [run]
  | succ n ih =>
    have hi : i < 5 := by omega
    have ht := ShrincsLayerIteration.bounds hash s ⟨i, hi⟩
    have hr := ih (i+1) (ShrincsLayerIteration.trace hash s ⟨i, hi⟩).state (by omega)
    simp only [run, dif_pos hi]
    exact ⟨by omega, by omega, by omega⟩

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (hs : Invariant i s) (h : i+n ≤ 5) (hp : s.pc = 5348)
    (fuel : Nat) (hf : 443230*n ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel-(run hash n i s).steps) (run hash n i s).state)).charge
        (run hash n i s).cycles (run hash n i s).blocks := by
  induction n generalizing i s fuel with
  | zero => simp only [run, Nat.sub_zero, charge_zero]
  | succ n ih =>
    have hi : i < 5 := by omega
    let j : Fin 5 := ⟨i, hi⟩
    have ht := ShrincsLayerIteration.bounds hash s j
    rw [ShrincsLayerIteration.execute_iteration hash s j hs hp fuel (by omega)]
    simp only [run, dif_pos hi]
    by_cases hn : n = 0
    · subst n
      dsimp only [run, j]
      simp only [Nat.add_zero]
    · have hp' : (ShrincsLayerIteration.trace hash s j).state.pc = 5348 := by
        rw [show (ShrincsLayerIteration.trace hash s j).state = next hash s j by rfl, next_pc]
        unfold ShrincsLayerAdvance.nextPc
        rw [if_neg]
        have hj : j.val = i := rfl
        omega
      have hr := ih (i+1) (ShrincsLayerIteration.trace hash s j).state (next_invariant hash s j)
        (by omega) hp' (fuel-(ShrincsLayerIteration.trace hash s j).steps) (by omega)
      rw [hr, charge_charge, Nat.sub_sub]

theorem loop_exit (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n = 5) (hn : n ≠ 0) : (run hash n i s).state.pc = 5688 := by
  induction n generalizing i s with
  | zero => contradiction
  | succ n ih =>
    have hi : i < 5 := by omega
    simp only [run, dif_pos hi]
    cases n with
    | zero =>
      change (next hash s ⟨i, hi⟩).pc = 5688
      rw [next_pc]
      have hi4 : i = 4 := by omega
      simp [ShrincsLayerAdvance.nextPc, hi4]
    | succ n => exact ih (i+1) _ (by omega) (by omega)

theorem full_bounds (hash : Hash) (s : MachineState) :
    (run hash 5 0 s).steps ≤ 2216150 ∧ (run hash 5 0 s).cycles ≤ 3029475 ∧
    (run hash 5 0 s).blocks ≤ 2720 := bounds hash 5 0 s (by decide)

theorem execute_all (hash : Hash) (s : MachineState) (hs : Invariant 0 s)
    (hp : s.pc = 5348) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+2216150) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+2216150-(run hash 5 0 s).steps) (run hash 5 0 s).state)).charge
        (run hash 5 0 s).cycles (run hash 5 0 s).blocks :=
  execute_loop hash 5 0 s hs (by decide) hp (fuel+2216150) (by omega)

end ShrincsGolfCandidate.ShrincsHypertreeLoop
#print axioms ShrincsGolfCandidate.ShrincsHypertreeLoop.execute_all
