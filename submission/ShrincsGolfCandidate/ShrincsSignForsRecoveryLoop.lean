import ShrincsGolfCandidate.ShrincsSignForsRecoveryIteration

/-! Composition of the ten compiled FORS tree iterations. -/
namespace ShrincsGolfCandidate.ShrincsSignForsRecoveryLoop
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsRecoveryIteration
open ShrincsSignAuthCost (Trace)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def run (hash : Hash) : Nat → Nat → MachineState → Trace
  | 0, _, s => ⟨s, 0, 0⟩
  | n+1, i, s =>
    if h : i < 10 then
      let j : Fin 10 := ⟨i, h⟩
      let rest := run hash n (i+1) (next hash s j)
      ⟨rest.state, (trace hash s j).steps+848+rest.steps,
        (trace hash s j).cycles+1147+rest.cycles⟩
    else ⟨s, 0, 0⟩

theorem run_succ (hash : Hash) (n i : Nat) (s : MachineState) (hi : i < 10) :
    run hash (n+1) i s =
      let j : Fin 10 := ⟨i, hi⟩
      let rest := run hash n (i+1) (next hash s j)
      ⟨rest.state, (trace hash s j).steps+848+rest.steps,
        (trace hash s j).cycles+1147+rest.cycles⟩ := by
  simp only [run, dif_pos hi]

theorem bounds (hash : Hash) (n i : Nat) (s : MachineState) (h : i+n ≤ 10) :
    (run hash n i s).steps ≤ 15109*n ∧ (run hash n i s).cycles ≤ 19311*n := by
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
    have hn := next_invariant hash s ⟨i, hi⟩
    have hr := ih (i+1) (next hash s ⟨i, hi⟩) (by omega) hn
    simp only [run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

private theorem execute_one (hash : Hash) (s : MachineState) (i : Fin 10)
    (hs : Invariant i.val s) (hp : s.pc = 4884) (fuel : Nat) (hf : 15109 ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel-((trace hash s i).steps+848)) (next hash s i))).charge
        ((trace hash s i).cycles+1147) 14 := by
  have he := execute_from_invariant hash s i hs hp (fuel-15109)
  rw [Nat.sub_add_cancel hf] at he
  have ht := (iteration_bounds hash s i).1
  rw [show fuel-15109+14261-(trace hash s i).steps =
    fuel-((trace hash s i).steps+848) by omega] at he
  exact he

theorem execute_loop (hash : Hash) (n i : Nat) (s : MachineState)
    (h : i+n ≤ 10) (hs : Invariant i s) (hp : s.pc = 4884)
    (fuel : Nat) (hf : 15109*n ≤ fuel) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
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
    · have hp' : (next hash s j).pc = 4884 := by
        rw [next_pc hash s j, if_neg]
        have hj : j.val = i := rfl
        omega
      have hr := ih (i+1) (next hash s j) (by omega)
        (next_invariant hash s j) hp' (fuel-((trace hash s j).steps+848)) (by omega)
      rw [hr, charge_charge]
      change _ = (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel-((trace hash s j).steps+848+(run hash n (i+1) (next hash s j)).steps))
        (run hash n (i+1) (next hash s j)).state)).charge
        ((trace hash s j).cycles+1147+(run hash n (i+1) (next hash s j)).cycles) (14*(n+1))
      rw [Nat.sub_sub]
      rw [show 14 + 14*n = 14*(n+1) by omega]

theorem ten_bounds (hash : Hash) (s : MachineState) :
    (run hash 10 0 s).steps ≤ 151250 ∧ (run hash 10 0 s).cycles ≤ 193110 :=
  have h := bounds hash 10 0 s (by decide)
  ⟨by omega, by omega⟩

theorem execute_ten (hash : Hash) (s : MachineState)
    (hs : Invariant 0 s) (hp : s.pc = 4884) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+151250) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage
        (fuel+151250-(run hash 10 0 s).steps) (run hash 10 0 s).state)).charge
        (run hash 10 0 s).cycles 140 :=
  execute_loop hash 10 0 s (by decide) hs hp (fuel+151250) (by omega)

end ShrincsGolfCandidate.ShrincsSignForsRecoveryLoop
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryLoop.execute_loop
#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryLoop.bounds

#print axioms ShrincsGolfCandidate.ShrincsSignForsRecoveryLoop.execute_ten
