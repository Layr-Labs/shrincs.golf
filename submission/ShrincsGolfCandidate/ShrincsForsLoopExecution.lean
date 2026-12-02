import ShrincsGolfCandidate.ShrincsForsLoopInvariant

/-! Composition of the ten compiled FORS tree iterations. -/
namespace ShrincsGolfCandidate.ShrincsForsLoopExecution
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsTreeExecution ShrincsForsTreeAdvance ShrincsForsLoopInvariant
open ShrincsForsAuthCost (Trace)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def run (hash : Hash) : Nat → Nat → MachineState → Trace
  | 0, _, s => ⟨s, 0, 0⟩
  | n+1, i, s =>
    if h : i < 10 then
      let j : Fin 10 := ⟨i, h⟩
      let rest := run hash n (i+1) (next hash s j)
      ⟨rest.state, (trace hash s j).steps+216+rest.steps,
        (trace hash s j).cycles+515+rest.cycles⟩
    else ⟨s, 0, 0⟩

theorem run_succ (hash : Hash) (n i : Nat) (s : MachineState) (hi : i < 10) :
    run hash (n+1) i s =
      let j : Fin 10 := ⟨i, hi⟩
      let rest := run hash n (i+1) (next hash s j)
      ⟨rest.state, (trace hash s j).steps+216+rest.steps,
        (trace hash s j).cycles+515+rest.cycles⟩ := by
  simp only [run, dif_pos hi]

theorem bounds (hash : Hash) (n i : Nat) (s : MachineState) (h : i+n ≤ 10) :
    (run hash n i s).steps ≤ 14480*n ∧ (run hash n i s).cycles ≤ 18666*n := by
  induction n generalizing i s with
  | zero => simp [run]
  | succ n ih =>
    have hi : i < 10 := by omega
    have hr := ih (i+1) (next hash s ⟨i, hi⟩) (by omega)
    have ht := iteration_bounds hash s ⟨i, hi⟩
    simp only [run, dif_pos hi]
    exact ⟨by omega, by omega⟩

theorem invariant (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 10) (hs : Invariant i s) :
    Invariant (i+n) (run hash n i s).state := by
  induction n generalizing i s with
  | zero => simpa [run] using hs
  | succ n ih =>
    have hi : i < 10 := by omega
    have hn := next_invariant hash s ⟨i, hi⟩ hs
    have hr := ih (i+1) (next hash s ⟨i, hi⟩) (by omega) hn
    simp only [run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

private theorem execute_one (hash : Hash) (s : MachineState) (i : Fin 10)
    (hs : Invariant i.val s) (hp : s.pc = 4520) (fuel : Nat) (hf : 14480 ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel-((trace hash s i).steps+216)) (next hash s i))).charge
        ((trace hash s i).cycles+515) 14 := by
  have he := execute_from_invariant hash s i hs hp (fuel-14464)
  rw [Nat.sub_add_cancel (by omega : 14464 ≤ fuel)] at he
  have ht := (iteration_bounds hash s i).1
  rw [show fuel-14464+14248-(trace hash s i).steps =
    fuel-((trace hash s i).steps+216) by omega] at he
  exact he

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 10) (hs : Invariant i s) (hp : s.pc = 4520)
    (fuel : Nat) (hf : 14480*n ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel-(run hash n i s).steps) (run hash n i s).state)).charge
        (run hash n i s).cycles (14*n) := by
  induction n generalizing i s fuel with
  | zero => simp only [run, Nat.sub_zero, Nat.mul_zero, charge_zero]
  | succ n ih =>
    have hi : i < 10 := by omega
    let j : Fin 10 := ⟨i, hi⟩
    have ht := iteration_bounds hash s j
    rw [execute_one hash s j hs hp fuel (by omega)]
    rw [run_succ hash n i s hi]
    by_cases hn : n = 0
    · subst n
      dsimp only [run]
    · have hp' : (next hash s j).pc = 4520 := by
        rw [next_pc hash s j hs.limit, if_neg]
        have hj : j.val = i := rfl
        omega
      have hr := ih (i+1) (next hash s j) (by omega)
        (next_invariant hash s j hs) hp' (fuel-((trace hash s j).steps+216)) (by omega)
      rw [hr, charge_charge]
      change _ = (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel-((trace hash s j).steps+216+(run hash n (i+1) (next hash s j)).steps))
        (run hash n (i+1) (next hash s j)).state)).charge
        ((trace hash s j).cycles+515+(run hash n (i+1) (next hash s j)).cycles) (14*(n+1))
      rw [Nat.sub_sub]
      rw [show 14 + 14*n = 14*(n+1) by omega]

theorem ten_bounds (hash : Hash) (s : MachineState) :
    (run hash 10 0 s).steps ≤ 144800 ∧ (run hash 10 0 s).cycles ≤ 186660 :=
  bounds hash 10 0 s (by decide)

theorem execute_ten (hash : Hash) (s : MachineState)
    (hs : Invariant 0 s) (hp : s.pc = 4520) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+144800) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+144800-(run hash 10 0 s).steps) (run hash 10 0 s).state)).charge
        (run hash 10 0 s).cycles 140 :=
  execute_loop hash 10 0 s (by decide) hs hp (fuel+144800) (by omega)

end ShrincsGolfCandidate.ShrincsForsLoopExecution
#print axioms ShrincsGolfCandidate.ShrincsForsLoopExecution.execute_loop
#print axioms ShrincsGolfCandidate.ShrincsForsLoopExecution.bounds

#print axioms ShrincsGolfCandidate.ShrincsForsLoopExecution.execute_ten
